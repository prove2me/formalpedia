-- Prove2me | Theorems.hex_a7.hex_be.Thm_GlobalTheory_FinPl_VLast_KernPf_symplectic_restrict_j_zero
-- name    : GlobalTheory.FinPl.VLast.KernPf.symplectic_restrict_j_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T10:47:01.296408+00:00
-- url     : https://prove2.me/theorems/a7be9c62-aa41-5e72-80d3-1b0999711e03
-- title:
--   Kern Pf: symplectic restrict j zero
-- statement:
--   The Kern Pf construction uses the symplectic restrict j zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WittDecompositionRankZeroExtRestriction.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WittDecompositionRankZeroExtRestriction.lean#L37-L39

import Mathlib
import Definitions.hex_1e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SmallQ
import Definitions.hex_e9.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawThetaIdentity
import Definitions.hex_eb.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HyperbolicZeroEmbeddingId
import Definitions.hex_9b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawWeilBiActionCommutes
import Definitions.hex_f2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepRankZeroWittEmbeddingValueAtZero
import Definitions.hex_8a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawDatumIsTwoVariableThetaFunction
import Definitions.hex_22.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittDecompositionRankZeroExtRestriction
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing MeasureTheory GlobalTheory.FinPl.VLast
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.VLast GlobalTheory.FinPl.VLast.KernPf
variable {D : D7}

theorem GlobalTheory.FinPl.VLast.KernPf.symplectic_restrict_j_zero {S S₀ : HSp D} (e : HypDec S S₀ 0) (T : HSp D) (w w' : WO S T) :
    symplOH S T w w' = symplOH S₀ T (wittCoreRestrictionHom e T w) (wittCoreRestrictionHom e T w') := by sorry
