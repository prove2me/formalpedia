-- Prove2me | Theorems.hex_7b.hex_54.Thm_WlocSk_PtD_inv_contOn
-- name    : WlocSk.PtD.inv_contOn
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:12:44.230678+00:00
-- url     : https://prove2.me/theorems/7b54a842-c448-5659-b482-5da22a1c9002
-- title:
--   Pt D: inv cont On
-- statement:
--   The Pt D construction uses the inv cont On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/AeProductMemUnipotentAndNilradical.lean#L33-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/AeProductMemUnipotentAndNilradical.lean#L33-L39

import Definitions.hex_69.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_PsiGenNorm
import Definitions.hex_33.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_AeProductMemUnipotentAndNilradical
import Theorems.hex_07.hex_7a.Thm_Formalism_FourierDecayAlt_P_B2x2_inv_contOn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped InnerProductSpace ENNReal
open WlocSk WlocSk.PtD
open WlocSk Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.WuDecay Formalism.L2.SG.SplitPrimeNormLemmas
variable {k r : ℕ}

theorem WlocSk.PtD.inv_contOn : ContinuousOn (fun h : Mat k r => h⁻¹) (Gr k r) := by sorry
