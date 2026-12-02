-- Prove2me | Theorems.hex_b6.hex_46.Thm_GlobalTheory_SplitResidueCard_card_quotient_of_ncard
-- name    : GlobalTheory.SplitResidueCard.card_quotient_of_ncard
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T13:10:52.158328+00:00
-- url     : https://prove2.me/theorems/b646c7c3-2a79-59ee-9e6a-4c8e2cbc2243
-- title:
--   Split Residue Card: card quotient of ncard
-- statement:
--   The Split Residue Card construction uses the card quotient of ncard property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CardResidueFieldTotallyRealTypePrime.lean#L54-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CardResidueFieldTotallyRealTypePrime.lean#L54-L73

import Mathlib
import Definitions.hex_0b.hex_b5.Def_Formalism_LocalToGlobal_HermitianForms_TiedSym
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_15.hex_2e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GSplit
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_dd.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CardResidueFieldTotallyRealTypePrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
open GlobalTheory GlobalTheory.SplitResidueCard

theorem GlobalTheory.SplitResidueCard.card_quotient_of_ncard {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {p : ℕ} (hp : p.Prime)
    (h : {v : HeightOneSpectrum (𝓞 E) | ((p : ℕ) : 𝓞 E) ∈ v.asIdeal}.ncard = Module.finrank ℚ E)
    (v : HeightOneSpectrum (𝓞 F)) (hv : ((p : ℕ) : 𝓞 F) ∈ v.asIdeal) :
    Nat.card (𝓞 F ⧸ v.asIdeal) = p := by sorry
