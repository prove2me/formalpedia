-- Prove2me | Theorems.hex_74.hex_08.Thm_Formalism_L2_G_Cmp_first_iff
-- name    : Formalism.L2.G.Cmp.first_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:11:52.436785+00:00
-- url     : https://prove2.me/theorems/7408ce38-bb25-4f1b-8baf-d8b6d1a2d941
-- title:
--   Cmp: first iff
-- statement:
--   The Cmp construction uses the first iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ClsHyp.lean#L42-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ClsHyp.lean#L42-L61

import Definitions.hex_7f.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CastGLSymmApply
import Definitions.hex_ef.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsHypA
import Definitions.hex_8d.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsHyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι' : Type} [Fintype ι'] {hc : ι' → HCParam R} {C : ColumnChain R ι' hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}
    {L : ColLevel R F E sp gp C A clsLat} {p nV : ℕ} {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq]

theorem Formalism.L2.G.Cmp.first_iff (I : LocId L p nV W Qq) (v : Fin nV) (x : GL (Fin R.k) (E ⊗[F] (I.plc v).adicCompletion F)) :
    (∀ y ∈ Formalism.L2.Herm.locL (I.plc v) L.Lb, ∃ y' ∈ Formalism.L2.Herm.locL (I.plc v) L.Lb,
      ∀ a, (splV I v (y' a)).1 = (splV I v (((x : Matrix (Fin R.k) (Fin R.k) _) *ᵥ y) a)).1) ↔
      ∀ a b, (((frV I v)⁻¹ * bc (fstV I v) x * frV I v : GL (Fin R.k) _) : Matrix (Fin R.k) (Fin R.k) _) a b ∈
        (I.plc v).adicCompletionIntegers F := by sorry
