-- Prove2me | Theorems.hex_82.hex_35.Thm_UpperTheory_Esk_ImaginaryPartBound_Tmem
-- name    : UpperTheory.Esk.ImaginaryPartBound.Tmem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:11:48.840933+00:00
-- url     : https://prove2.me/theorems/8235e4bc-7af3-4367-8e89-87b6a4d7c27d
-- title:
--   Imaginary Part Bound: Tmem
-- statement:
--   The Imaginary Part Bound construction uses the Tmem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ImaginaryPartBoundProof.lean#L209-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ImaginaryPartBoundProof.lean#L209-L224

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_f4.hex_07.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ImaginaryPartBoundProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ImaginaryPartBound
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)

theorem UpperTheory.Esk.ImaginaryPartBound.Tmem (a : Gf) (δ : GL (Fin 2) F) (γ : PG F) (ω : D.Om)
    (hs : γ • ω = (show D.Om from ((D.rep ω * a : Gf) : Gf ⧸ D.H))) :
    ((δ : PG F) * γ * (δ : PG F)⁻¹) • ((δ : PG F) • ω) ∈ T D a ((δ : PG F) • ω) := by sorry
