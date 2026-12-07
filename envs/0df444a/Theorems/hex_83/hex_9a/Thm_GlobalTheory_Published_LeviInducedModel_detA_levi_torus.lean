-- Prove2me | Theorems.hex_83.hex_9a.Thm_GlobalTheory_Published_LeviInducedModel_detA_levi_torus
-- name    : GlobalTheory.Published.LeviInducedModel.detA_levi_torus
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:52:25.974492+00:00
-- url     : https://prove2.me/theorems/839a9427-7652-5a2b-8514-6f826e375c13
-- title:
--   Levi Induced Model: det A levi torus
-- statement:
--   The Levi Induced Model construction uses the det A levi torus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/DetALeviTorus.lean#L44-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/DetALeviTorus.lean#L44-L60

import Mathlib
import Definitions.hex_7c.hex_cd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LeviCentreInducedUnitary_f8fe54213d4a79ad
import Definitions.hex_24.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsInhabitant_47cb655a117960e3
import Definitions.hex_d8.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DetALeviTorus_8fac101de53ce0a1
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_c4.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_small

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Published.LeviCentreModel
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.LeviInducedModel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.Published.LeviInducedModel.detA_levi_torus (δ : E) (t : (AE F E)ˣ) (m : UA σ (big F δ).J)
    (hm : IsLevi (W₁ := small F δ) (pl E) t 1 m) : detA (big F δ).J m = t.1 * cA σ (t⁻¹).1 := by sorry
