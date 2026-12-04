-- Prove2me | Theorems.hex_83.hex_28.Thm_GlobalTheory_UnitPerp_hasComplement_of_basis
-- name    : GlobalTheory.UnitPerp.hasComplement_of_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:06:11.563555+00:00
-- url     : https://prove2.me/theorems/83285a0e-c977-5d85-90bb-559b50236e3a
-- title:
--   Unit Perp: has Complement of basis
-- statement:
--   The Unit Perp construction uses the has Complement of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HasComplementOfBasis.lean#L67-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HasComplementOfBasis.lean#L67-L149

import Mathlib
import Definitions.hex_8a.hex_b9.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_UnitVectorOrthogonal
import Definitions.hex_fa.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnramifiedOfIsCMUnram
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_3b.hex_59.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Landherr__LandherrStIffLandherr_9fec213082f17e18
import Definitions.hex_15.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HasComplementOfBasis
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_a1.hex_e1.Thm_P2M_Formalism_BasicNotions_Examples__star_isIntegral_8bceb60418dc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.BasicNotions.Examples₂ GlobalTheory.IndefiniteRowSideFullHecke.UnitVectorOrthogonal
open scoped Matrix
open GlobalTheory GlobalTheory.UnitPerp
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem GlobalTheory.UnitPerp.hasComplement_of_basis (W : HSpace E) {n : ℕ} (b : Module.Basis (Fin (n + 1)) E W.V)
    (neg : Fin (n + 1) → Bool)
    (hb : ∀ i j, W.hT (b i) (b j) = if i = j then sgn (neg i) else 0) (k : Fin (n + 1)) {p q : ℕ}
    (hk : OfKind (stdSpace (E := E) star_isIntegral n (fun i => neg (k.succAbove i)) p q) n p q) :
    HasComplement W (b k) n p q := by sorry
