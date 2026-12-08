-- Prove2me | Theorems.hex_cf.hex_db.Thm_GlobalTheory_FinPtsGen_mem_refl
-- name    : GlobalTheory.FinPtsGen.mem_refl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T02:42:24.796717+00:00
-- url     : https://prove2.me/theorems/cfdbcda4-024b-5f5e-bd75-256b734a5384
-- title:
--   Fin Pts Gen: mem refl
-- statement:
--   The Fin Pts Gen construction uses the mem refl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteUnitaryPointsMemOfLevelAndSplitPlace.lean#L298-L364
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteUnitaryPointsMemOfLevelAndSplitPlace.lean#L298-L364

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_fd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialRatAndSplit
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_c0.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegralBasisOfLatticeAtPlaceStable
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_99.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsDvdCoprimeMulPow
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_13.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteUnitaryPointsMemOfLevelAndSplitPlace
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MeasureTheory
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FinPtsGen
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts IsDedekindDomain NumberField
open GlobalTheory.IdemModTwo GlobalTheory.Member GlobalTheory.UnRep GlobalTheory.UnitarySplit GlobalTheory.SplitCharTrivial
open scoped TensorProduct
variable {D : D7} {V : HSp D} (H : Subgroup (GA D V))
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

theorem GlobalTheory.FinPtsGen.mem_refl {N : ℕ} (hN : 0 < N) (hroot : ∀ g ∈ GfC V, ∀ m : ℕ, 0 < m → g ^ m ∈ H → g ∈ H)
    (hcong : ∀ k ∈ GfC V, FinCong V N k → k ∈ H)
    (hs : ∀ e, IsSplitIdem D e → ∀ g, Formalism.L2.Theta.SuppAt e V g → g ∈ H)
    {P : Matrix (Fin V.rank) (Fin V.rank) D.host.E} (hP : P * P = P)
    (hJ : Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) P * V.gram = V.gram * P)
    {u : D.host.E} (hu : u * cF D u = 1) : pFin V (rfA hP hJ _ (norm_incA hu)) ∈ H := by sorry
