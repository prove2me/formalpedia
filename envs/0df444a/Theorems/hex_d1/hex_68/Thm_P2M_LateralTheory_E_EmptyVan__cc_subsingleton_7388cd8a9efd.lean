-- Prove2me | Theorems.hex_d1.hex_68.Thm_P2M_LateralTheory_E_EmptyVan__cc_subsingleton_7388cd8a9efd
-- name    : P2M_LateralTheory_E_EmptyVan__cc_subsingleton_7388cd8a9efd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:31:12.771127+00:00
-- url     : https://prove2.me/theorems/d168daa0-5c16-5d9e-8ecc-9ce65e5fa8e6
-- title:
--   P2 M Lateral Theory E Empty Van  cc subsingleton 7388cd8a9efd: P2 M Lateral Theory E Empty Van  cc subsingleton 7388cd8a9efd
-- statement:
--   The P2 M Lateral Theory E Empty Van  cc subsingleton 7388cd8a9efd construction uses the P2 M Lateral Theory E Empty Van  cc subsingleton 7388cd8a9efd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EmptyVan2.lean#L38-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EmptyVan2.lean#L38-L47

import Definitions.hex_8b.hex_d2.Def_Development_EtaleCohomology_EtaleSheaves_CoverPf
import Definitions.hex_4a.hex_a6.Def_Development_EtaleCohomology_EtaleSheaves_EmptyVan2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.EmptyVan₂

theorem P2M_LateralTheory_E_EmptyVan__cc_subsingleton_7388cd8a9efd {C : Type*} [Category C] [Preadditive C] {K L : CochainComplex C ℤ}
    (hK : ∀ m, IsZero (K.X m)) (n : ℤ) : Subsingleton (CohomologyClass K L n) := by sorry

alias «LateralTheory».«E».«EmptyVan₂».«cc_subsingleton» := P2M_LateralTheory_E_EmptyVan__cc_subsingleton_7388cd8a9efd
