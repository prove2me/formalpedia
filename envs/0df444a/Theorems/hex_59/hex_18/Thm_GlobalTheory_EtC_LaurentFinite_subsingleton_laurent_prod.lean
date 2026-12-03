-- Prove2me | Theorems.hex_59.hex_18.Thm_GlobalTheory_EtC_LaurentFinite_subsingleton_laurent_prod
-- name    : GlobalTheory.EtC.LaurentFinite.subsingleton_laurent_prod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:22:22.117+00:00
-- url     : https://prove2.me/theorems/591860e7-edc7-5f8c-87cc-f810fe3a343d
-- title:
--   Laurent Finite: subsingleton laurent prod
-- statement:
--   The Laurent Finite construction uses the subsingleton laurent prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistCohomologyLaurentVanishingFiniteAlgebra.lean#L91-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistCohomologyLaurentVanishingFiniteAlgebra.lean#L91-L98

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_c5.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyProdRingProjectionsBijective
import Definitions.hex_bd.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAlgebraStrictlyHenselianInductionStatement
import Definitions.hex_55.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyLaurentVanishingFiniteAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial GlobalTheory.EtC GlobalTheory.EtC.GmStep
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.LaurentFinite

theorem GlobalTheory.EtC.LaurentFinite.subsingleton_laurent_prod (q : ℕ) (n i : ℤ) (T₁ T₂ : Type) [CommRing T₁] [CommRing T₂]
    (h₁ : Subsingleton (Ht q (sp (LaurentPolynomial T₁)) n i))
    (h₂ : Subsingleton (Ht q (sp (LaurentPolynomial T₂)) n i)) :
    Subsingleton (Ht q (sp (LaurentPolynomial (T₁ × T₂))) n i) := by sorry
