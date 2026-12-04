-- Prove2me | Theorems.hex_6e.hex_6c.Thm_Formalism_L2_Col_rlt_finite_res
-- name    : Formalism.L2.Col.rlt_finite_res
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:56:48.43238+00:00
-- url     : https://prove2.me/theorems/6e6c8b53-f2fe-5d3d-a0f2-e1f855b476fc
-- title:
--   Col: rlt finite res
-- statement:
--   The Col construction uses the rlt finite res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelTop.lean#L23-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelTop.lean#L23-L46

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_5e.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlobApprox
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct Valued RestrictedProduct Topology
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn resS oToS frGL intGL)
variable {F : Type} [Field F] [NumberField F]

theorem Formalism.L2.Col.rlt_finite_res (v : HeightOneSpectrum (𝓞 F)) : Finite 𝓀[v.adicCompletion F] := by sorry
