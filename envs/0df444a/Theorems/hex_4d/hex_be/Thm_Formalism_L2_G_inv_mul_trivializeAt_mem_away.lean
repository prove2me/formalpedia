-- Prove2me | Theorems.hex_4d.hex_be.Thm_Formalism_L2_G_inv_mul_trivializeAt_mem_away
-- name    : Formalism.L2.G.inv_mul_trivializeAt_mem_away
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T05:11:41.484789+00:00
-- url     : https://prove2.me/theorems/4dbea8e4-5815-5701-814d-da5974a88f5d
-- title:
--   G: inv mul trivialize At mem away
-- statement:
--   The G construction uses the inv mul trivialize At mem away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/IdemMulCompl.lean#L150-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/IdemMulCompl.lean#L150-L159

import Definitions.hex_83.hex_ad.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_FiniteClassSetOfLe
import Definitions.hex_c9.hex_ee.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_IdemMulCompl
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
open Formalism Formalism.L2 Formalism.L2.G
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι' : Type} [Fintype ι'] {hc : ι' → HCParam R} {C : ColumnChain R ι' hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}

theorem Formalism.L2.G.inv_mul_trivializeAt_mem_away (L : ColLevel R F E sp gp C A clsLat) (p : ℕ)
    (y : UPts sp.cm.sig sp.gram0 (FiniteAdeleRing (𝓞 F) F)) :
    ((y⁻¹ * trivP sp p y : UPts sp.cm.sig sp.gram0 (FiniteAdeleRing (𝓞 F) F)) :
      GL (Fin R.k) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) ∈ Formalism.L2.Herm.awayFrom₂ L p := by sorry
