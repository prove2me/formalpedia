-- Prove2me | Theorems.hex_69.hex_f0.Thm_GlobalTheory_Proof_EqOneOfMembership_isOfFinOrder_of_mem
-- name    : GlobalTheory.Proof.EqOneOfMembership.isOfFinOrder_of_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:40:07.014411+00:00
-- url     : https://prove2.me/theorems/69f0ddc4-458e-5ac1-ae69-3dcecca2537e
-- title:
--   Eq One Of Membership: is Of Fin Order of mem
-- statement:
--   The Eq One Of Membership construction uses the is Of Fin Order of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EqOneOfMembership.lean#L172-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EqOneOfMembership.lean#L172-L199

import Mathlib
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_ce.hex_3f.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_TrivialColumnStabiliser
import Definitions.hex_21.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqOneOfMembership
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.EqOneOfMembership
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Formalism.MainNotions.StandardLattice GlobalTheory.IndefiniteRowSideFullHecke.TrivialColumnStabiliser
open scoped TensorProduct
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι : Type} [Fintype ι] {hc : ι → HCParam R} {C : ColumnChain R ι hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}

theorem GlobalTheory.Proof.EqOneOfMembership.isOfFinOrder_of_mem (L : ColLevel R F E sp gp C A clsLat)
    {y : GL (Fin R.k) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)}
    (hy : y ∈ UPts sp.cm.sig sp.gram0 (FiniteAdeleRing (𝓞 F) F))
    {γ : GL (Fin R.k) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)}
    (hγ1 : γ ∈ ratPts sp.cm.sig sp.gram0 (FiniteAdeleRing (𝓞 F) F))
    (hγ2 : y⁻¹ * γ * y ∈ L.U) : IsOfFinOrder γ := by sorry
