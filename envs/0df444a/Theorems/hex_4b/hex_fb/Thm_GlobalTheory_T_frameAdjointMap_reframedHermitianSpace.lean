-- Prove2me | Theorems.hex_4b.hex_fb.Thm_GlobalTheory_T_frameAdjointMap_reframedHermitianSpace
-- name    : GlobalTheory.T.frameAdjointMap_reframedHermitianSpace
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:30:50.84128+00:00
-- url     : https://prove2.me/theorems/4bfb0d2e-f374-532d-8549-d0d57c5bc3d5
-- title:
--   T: frame Adjoint Map reframed Hermitian Space
-- statement:
--   The T construction uses the frame Adjoint Map reframed Hermitian Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FrameAdjointMapReframedHermitianSpaceStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FrameAdjointMapReframedHermitianSpaceStatement.lean#L14-L15

import Mathlib
import Definitions.hex_49.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrameAdjointMapReframedHermitianSpace
import Mathlib
import Definitions.hex_22.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RevPosRevPos
import Definitions.hex_1f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MapAFrPMulFrPinv
import Definitions.hex_92.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrameAdjointMapReframedHermitianSpaceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open GlobalTheory.AdSpan.ReVec
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.frameAdjointMap_reframedHermitianSpace : ∀ (D : D7) (S T : HSp D) (b : Module.Basis (Fin S.rank) D.host.E S.V) (βS : GL (Fin S.rank) (Lev.EAf D)) (βT : GL (Fin T.rank) (Lev.EAf D)) (x : WO (reS S b) T), frMapAdj (reS S b) T (frPinvGL S b * βS) βT x = frMapAdj S T βS βT (reW S T b x) := by sorry
