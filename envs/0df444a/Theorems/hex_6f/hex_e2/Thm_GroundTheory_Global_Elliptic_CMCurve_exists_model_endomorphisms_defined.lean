-- Prove2me | Theorems.hex_6f.hex_e2.Thm_GroundTheory_Global_Elliptic_CMCurve_exists_model_endomorphisms_defined
-- name    : GroundTheory.Global.Elliptic.CMCurve.exists_model_endomorphisms_defined
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:03:14.416753+00:00
-- url     : https://prove2.me/theorems/6fe235f1-6a02-5e11-8939-843256479405
-- title:
--   CMCurve: exists model endomorphisms defined
-- statement:
--   The CMCurve construction uses the exists model endomorphisms defined property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AlgebraicityDescent.lean#L136-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AlgebraicityDescent.lean#L136-L149

import Mathlib
import Definitions.hex_60.hex_4b.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityGalois
import Definitions.hex_1d.hex_30.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module WeierstrassCurve GroundTheory.Arith.Abelian IntermediateField Polynomial
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (hK : finrank ℚ K = 2)
  [IsTotallyComplex K]
include hK

theorem GroundTheory.Global.Elliptic.CMCurve.exists_model_endomorphisms_defined (E : CMCurve K) :
    ∃ (W : WeierstrassCurve K⟮E.curve.j⟯) (_ : W.IsElliptic) (C : VariableChange ℂ),
      C • W.baseChange ℂ = E.curve ∧
        ∀ ψ : Isogeny (W.baseChange ℂ) (W.baseChange ℂ),
          ∃ φ : Isogeny W W, φ.map (algebraMap K⟮E.curve.j⟯ ℂ) = ψ := by sorry
