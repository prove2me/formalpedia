-- Prove2me | Theorems.hex_c4.hex_c3.Thm_Formalism_IndefR_principalLevelFrame_cong_dvd_mem
-- name    : Formalism.IndefR.principalLevelFrame.cong_dvd_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:15:50.117567+00:00
-- url     : https://prove2.me/theorems/c4c30674-51f6-5547-88f1-5c31969c06ad
-- title:
--   principal Level Frame: cong dvd mem
-- statement:
--   The principal Level Frame construction uses the cong dvd mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CongNatCastEqOneTmul.lean#L73-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CongNatCastEqOneTmul.lean#L73-L77

import Definitions.hex_0a.hex_9b.Def_Formalism_LocalToGlobal_IndefiniteReal_PrincipalLevelFrame
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_15.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_CongNatCastEqOneTmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.principalLevelFrame
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => NumberField.maximalRealSubfield L

theorem Formalism.IndefR.principalLevelFrame.cong_dvd_mem {x : ReciprocityTheory.Aut.AL L} {d e : ℕ} (hx : (d : ReciprocityTheory.Aut.AL L) * x ∈ ReciprocityTheory.Aut.ALint L) (hde : d ∣ e) :
    (e : ReciprocityTheory.Aut.AL L) * x ∈ ReciprocityTheory.Aut.ALint L := by sorry
