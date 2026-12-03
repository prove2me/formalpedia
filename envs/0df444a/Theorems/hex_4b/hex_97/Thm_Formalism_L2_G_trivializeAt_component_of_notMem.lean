-- Prove2me | Theorems.hex_4b.hex_97.Thm_Formalism_L2_G_trivializeAt_component_of_notMem
-- name    : Formalism.L2.G.trivializeAt_component_of_notMem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T05:12:31.94689+00:00
-- url     : https://prove2.me/theorems/4b97e42a-51c7-52f4-8844-f88822e68cd1
-- title:
--   G: trivialize At component of not Mem
-- statement:
--   The G construction uses the trivialize At component of not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/IdemMulCompl.lean#L143-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/IdemMulCompl.lean#L143-L148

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

theorem Formalism.L2.G.trivializeAt_component_of_notMem (p : ℕ) (y : UPts sp.cm.sig sp.gram0 (FiniteAdeleRing (𝓞 F) F)) (v : HeightOneSpectrum (𝓞 F))
    (h : ((p : ℕ) : 𝓞 F) ∉ v.asIdeal) :
    bc (prV (E := E) v) (trivP sp p y : GL (Fin R.k) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) =
      bc (prV (E := E) v) (y : GL (Fin R.k) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) := by sorry
