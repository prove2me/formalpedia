-- Prove2me | Theorems.hex_84.hex_2f.Thm_Formalism_MainNotions_ColumnSystems_Pf_pairProd_pol
-- name    : Formalism.MainNotions.ColumnSystems.Pf.pairProd_pol
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T17:30:54.351254+00:00
-- url     : https://prove2.me/theorems/842f833d-afa2-5e76-8b54-db49d820aca2
-- title:
--   Pf: pair Prod pol
-- statement:
--   The Pf construction uses the pair Prod pol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/DensitySumsAndDomination.lean#L81-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/DensitySumsAndDomination.lean#L81-L91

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
variable {O : Type} [CommRing O] [IsDomain O] {s r : ℕ} [NeZero r]

theorem Formalism.MainNotions.ColumnSystems.Pf.pairProd_pol (K : Type) [CommRing K] [Nontrivial K] (S : SegData s) (k : Fin S.t → ℕ) :
    ∏ l, pairU K r S l ^ k l ∈ Pol K r (fun a : Fin (2 * s + 1) => jE S k (a.val / 2)) := by sorry
