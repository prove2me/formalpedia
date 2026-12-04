-- Prove2me | Theorems.hex_d2.hex_31.Thm_Formalism_L2_Col_mem_kOne_of_congruent_one
-- name    : Formalism.L2.Col.mem_kOne_of_congruent_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:57:08.252994+00:00
-- url     : https://prove2.me/theorems/d23114e9-4772-5d6a-b546-02010e1726df
-- title:
--   Col: mem k One of congruent one
-- statement:
--   The Col construction uses the mem k One of congruent one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelTop.lean#L225-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelTop.lean#L225-L268

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_5e.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlobApprox
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct Valued RestrictedProduct Topology
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn resS oToS frGL intGL)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E))
local notation "𝒜" => E ⊗[F] Formalism.L2.Herm.Af F

theorem Formalism.L2.Col.mem_kOne_of_congruent_one (a : 𝓞 E) (haT : ∀ P ∈ ST, a ∈ P.asIdeal) (haG : ∀ P ∈ SG, a ∈ P.asIdeal) {u : GL (Fin n) 𝒜} (hu : u ∈ UAd hc n)
    (s : Fin n → Fin n → Formalism.L2.Herm.intAf F E)
    (hs : ∀ i j, (u : Matrix (Fin n) (Fin n) 𝒜) i j = (1 : Matrix (Fin n) (Fin n) 𝒜) i j + iA F E (algebraMap (𝓞 E) E a) * s i j) :
    u ∈ K1 hc n ST SG := by sorry
