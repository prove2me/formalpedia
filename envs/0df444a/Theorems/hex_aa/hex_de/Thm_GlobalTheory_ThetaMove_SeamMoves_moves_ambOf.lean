-- Prove2me | Theorems.hex_aa.hex_de.Thm_GlobalTheory_ThetaMove_SeamMoves_moves_ambOf
-- name    : GlobalTheory.ThetaMove.SeamMoves.moves_ambOf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T15:45:45.923249+00:00
-- url     : https://prove2.me/theorems/aadebf27-2e25-55e8-bdab-eccbe13923dc
-- title:
--   Seam Moves: moves amb Of
-- statement:
--   The Seam Moves construction uses the moves amb Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/DeltaNeZero.lean#L100-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/DeltaNeZero.lean#L100-L134

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_ba.hex_1f.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostRank
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_7c.hex_36.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InterTransport
import Definitions.hex_e4.hex_53.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FieldIsoSelfDualAndPeriodLatticesAgreeStatement
import Definitions.hex_b1.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MovedVacuumMemThetaFunctionsAndMovesStatement
import Definitions.hex_1e.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadraticFormIntegralOfSelfDualPeriodLatticesStatement
import Definitions.hex_bf.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DeltaNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions Formalism.L2.Th1.H GlobalTheory.ThetaMove GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree
noncomputable section
open GlobalTheory GlobalTheory.ThetaMove GlobalTheory.ThetaMove.SeamMoves
variable {X : Fields} {D : D7} (s : Seam D X) {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ)
  (cD : D.what₂.Tau → ℂ)

theorem GlobalTheory.ThetaMove.SeamMoves.moves_ambOf : ∀ (X : Fields) (D : D7) (s : Seam D X) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ) (a b : ℕ), X.Ok → s.Ok → TaylorLogMetric.IsCurveIdeal D cc → TaylorLogMetric.IsChi D χ → B.EqP χ → B.LatAll → B.ThZeroMem a b → Even a → Even b → Moves (ambOf s B χ cD) a b := by sorry
