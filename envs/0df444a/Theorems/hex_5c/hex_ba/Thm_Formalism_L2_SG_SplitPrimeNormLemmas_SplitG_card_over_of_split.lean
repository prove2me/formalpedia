-- Prove2me | Theorems.hex_5c.hex_ba.Thm_Formalism_L2_SG_SplitPrimeNormLemmas_SplitG_card_over_of_split
-- name    : Formalism.L2.SG.SplitPrimeNormLemmas.SplitG.card_over_of_split
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:48:49.641301+00:00
-- url     : https://prove2.me/theorems/5cba2bec-05f8-4e6b-abd9-2e218c9bb65a
-- title:
--   Split G: card over of split
-- statement:
--   The Split G construction uses the card over of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/SplitPrimeCounts/LsSetresSplit.lean#L34-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/SplitPrimeCounts/LsSetresSplit.lean#L34-L79

import Mathlib
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_49.hex_e8.Def_ReciprocityTheory_ReductiveGroups_PlaceCounting_RaySplA
import Definitions.hex_36.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SplitPrimeCounts_LsSetresSplit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.SplitPrimeNormLemmas
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.SplitPrimeNormLemmas Formalism.L2.SG.SplitPrimeNormLemmas.SplitG

theorem Formalism.L2.SG.SplitPrimeNormLemmas.SplitG.card_over_of_split (F E L : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Field L]
    [NumberField L] [Algebra F E] [Algebra E L] (p : ℕ) (hp : p.Prime)
    (hall : ∀ W : HeightOneSpectrum (𝓞 L), ((p : ℕ) : 𝓞 L) ∈ W.asIdeal →
      W.asIdeal.ramificationIdx ℤ = 1 ∧ W.asIdeal.inertiaDeg ℤ = 1)
    (v : HeightOneSpectrum (𝓞 F)) (hv : ((p : ℕ) : 𝓞 F) ∈ v.asIdeal) :
    Nat.card {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal} =
      Module.finrank F E := by sorry
