-- Prove2me | Theorems.hex_bb.hex_f5.Thm_GlobalTheory_T_exists_isPullDeg_whole_spectrum
-- name    : GlobalTheory.T.exists_isPullDeg_whole_spectrum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T00:53:00.265486+00:00
-- url     : https://prove2.me/theorems/bbf51792-69f5-57b0-840c-469d287dc8cf
-- title:
--   T: exists is Pull Deg whole spectrum
-- statement:
--   The T construction uses the exists is Pull Deg whole spectrum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPullDegWholeSpectrumStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPullDegWholeSpectrumStatement.lean#L10-L11

import Mathlib
import Definitions.hex_3a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullDegWholeSpectrum
import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_47.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullDegWholeSpectrumStatement
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_isPullDeg_whole_spectrum : ∀ {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {i : R →+* R'} {D : DegPre R} {D' : DegPre R'} (p : IsPullDeg i D D'), Nonempty (PsiOn D ⊤) → ∃ p' : IsPullDeg i D D', p'.W = ⊤ ∧ p'.e.hom.left ≫ pullback.fst D.P.A.hom (specOf i) = p.e.hom.left ≫ pullback.fst D.P.A.hom (specOf i) ∧ ∀ x, p'.xe x = p.xe x := by sorry
