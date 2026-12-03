-- Prove2me | Theorems.hex_65.hex_bc.Thm_Formalism_L2_G_trivializeAt_component_eq_one_of_mem
-- name    : Formalism.L2.G.trivializeAt_component_eq_one_of_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T05:11:41.312295+00:00
-- url     : https://prove2.me/theorems/65bc73dc-dae8-5a80-a391-5937d5dd48ba
-- title:
--   G: trivialize At component eq one of mem
-- statement:
--   The G construction uses the trivialize At component eq one of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/IdemMulCompl.lean#L137-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/IdemMulCompl.lean#L137-L141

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

theorem Formalism.L2.G.trivializeAt_component_eq_one_of_mem (p : ℕ) (y : UPts sp.cm.sig sp.gram0 (FiniteAdeleRing (𝓞 F) F)) (v : HeightOneSpectrum (𝓞 F))
    (h : ((p : ℕ) : 𝓞 F) ∈ v.asIdeal) :
    bc (prV (E := E) v) (trivP sp p y : GL (Fin R.k) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) = 1 := by sorry
