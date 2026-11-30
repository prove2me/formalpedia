-- Prove2me | Theorems.hex_c9.hex_29.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_stepA_mat
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.stepA_mat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:21:31.795904+00:00
-- url     : https://prove2.me/theorems/c929c540-c915-5746-b21f-0d6eeb138657
-- title:
--   Theta Mbe0 GWork: step A mat
-- statement:
--   The Theta Mbe0 GWork construction uses the step A mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormInverseCounting/HatZSecondProjTranspose.lean#L81-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormInverseCounting/HatZSecondProjTranspose.lean#L81-L107

import Definitions.hex_29.hex_fd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_StepLiftG
import Definitions.hex_0d.hex_7f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_HatZSecondProjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {g : SplitG M.L} {r : ℕ}

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.stepA_mat (hs : M.split = some g) (T T' : F) (Zh₁ Zh₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) E)
    (Z₁ Z₂ : M.Mat (r + 1)) (hZ₁ : Z₁.Z.map M.R.subtype = HermSp.ZZplusOf M Zh₁ T T')
    (hZ₂ : Z₂.Z.map M.R.subtype = HermSp.ZZplusOf M Zh₂ T T') (P Q : Matrix (Fin (r + 1)) (Fin (r + 1)) M.R)
    (hPQ : P * Z₁.Z = Z₂.Z * Q) (hPe : ∀ i, P i (Fin.last r) = if i = Fin.last r then 1 else 0)
    (hQe : ∀ j, Q (Fin.last r) j = if j = Fin.last r then 1 else 0) :
    Matrix.fromBlocks (P.map (rh1 g)) 0 0 (P.map (rh2 g)) * (gHat g Zh₁ T T').transpose =
      (gHat g Zh₂ T T').transpose * Matrix.fromBlocks (Q.map (rh2 g)) 0 0 (Q.map (rh1 g)) := by sorry
