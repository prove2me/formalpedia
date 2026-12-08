-- Prove2me | Theorems.hex_c6.hex_b8.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_pol_prod__f64839c4ca35
-- name    : P2M_Formalism_MainNotions_ColumnSystems_Pf_pol_prod__f64839c4ca35
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T17:13:42.607484+00:00
-- url     : https://prove2.me/theorems/c6b846e8-9bd6-5b78-b353-1250fcaf2f38
-- title:
--   P2 M Formalism Main Notions Column Systems Pf pol prod  f64839c4ca35: P2 M Formalism Main Notions Column Systems Pf pol prod  f64839c4ca35
-- statement:
--   The P2 M Formalism Main Notions Column Systems Pf pol prod  f64839c4ca35 construction uses the P2 M Formalism Main Notions Column Systems Pf pol prod  f64839c4ca35 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/DensitySumsAndDomination.lean#L33-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/DensitySumsAndDomination.lean#L33-L40

import Definitions.hex_dc.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestSegCore
import Definitions.hex_b3.hex_aa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RecursionWithDensities
import Definitions.hex_22.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_LatticeLeSpanPsiImage
import Definitions.hex_54.hex_10.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_DivDerZero
import Definitions.hex_ab.hex_22.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_DensitySumsAndDomination
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {K : Type} [CommRing K] {ι : Type} {n : ℕ}

theorem P2M_Formalism_MainNotions_ColumnSystems_Pf_pol_prod__f64839c4ca35 {κ : Type} (s : Finset κ) (d : κ → ι → ℕ) (f : κ → MvPolynomial (ι × Fin n) K)
    (h : ∀ i ∈ s, f i ∈ Pol K n (d i)) : ∏ i ∈ s, f i ∈ Pol K n (∑ i ∈ s, d i) := by sorry

alias «Formalism».«MainNotions».«ColumnSystems».«Pf».«pol_prod'» := P2M_Formalism_MainNotions_ColumnSystems_Pf_pol_prod__f64839c4ca35
