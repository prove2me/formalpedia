-- Prove2me | Theorems.hex_6e.hex_94.Thm_GlobalTheory_ReframeClauses_first_integral
-- name    : GlobalTheory.ReframeClauses.first_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:13:57.455068+00:00
-- url     : https://prove2.me/theorems/6e942b70-75a9-5a6a-91d7-69bebf43d7dd
-- title:
--   Reframe Clauses: first integral
-- statement:
--   The Reframe Clauses construction uses the first integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ReFrameIffReframeIntegral.lean#L279-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ReFrameIffReframeIntegral.lean#L279-L320

import Mathlib
import Definitions.hex_9d.hex_24.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProofFree
import Definitions.hex_88.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrames
import Definitions.hex_d7.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPfA
import Definitions.hex_fd.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneralizedScalarsNumberField
import Definitions.hex_f1.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReFrameIffReframeIntegral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ReframeClauses
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open IsDedekindDomain
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.GeneralizedScalarsNumberField
open Formalism.L2.PjFree (FrBaseChg ReFrame XoNumPt TanLin SClause IntRebase)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
variable (Xo c)
variable {Xo c}

theorem GlobalTheory.ReframeClauses.first_integral (hT : TanLin Xo) (hR : IntRebase Xo c) (hU : IntDiagUnit Xo c) (T : CDVR)
    (io : c.F →+* T.Fr) (y z : IntFr Xo c T io) : letI := io.toAlgebra
    z.1.x = y.1.x → ∀ (τ : E →+* ℂ) (i : Fin (Dw.mult τ)), (∀ j, i ≤ j) → ∀ a : Fin (Dw.mult τ) → T.Fr,
      IsCombAt y.1.x (y.1.u τ) a (z.1.u τ i) → ∀ j, a j ∈ Set.range (algebraMap T.V T.Fr) := by sorry
