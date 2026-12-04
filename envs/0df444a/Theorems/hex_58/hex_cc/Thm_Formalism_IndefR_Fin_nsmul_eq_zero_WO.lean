-- Prove2me | Theorems.hex_58.hex_cc.Thm_Formalism_IndefR_Fin_nsmul_eq_zero_WO
-- name    : Formalism.IndefR.Fin.nsmul_eq_zero_WO
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:43:55.207677+00:00
-- url     : https://prove2.me/theorems/58cc0a82-7638-5b67-a694-ea68dcb57aad
-- title:
--   Fin: nsmul eq zero WO
-- statement:
--   The Fin construction uses the nsmul eq zero WO property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/PlaceInst.lean#L43-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/PlaceInst.lean#L43-L52

import Definitions.hex_fc.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceHeis
import Definitions.hex_76.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceInst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D)

theorem Formalism.IndefR.Fin.nsmul_eq_zero_WO {k : ℕ} (hk : 0 < k) {t : WO S T} (h : k • t = 0) : t = 0 := by sorry
