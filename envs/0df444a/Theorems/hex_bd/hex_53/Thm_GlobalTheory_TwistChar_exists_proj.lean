-- Prove2me | Theorems.hex_bd.hex_53.Thm_GlobalTheory_TwistChar_exists_proj
-- name    : GlobalTheory.TwistChar.exists_proj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:10:11.998516+00:00
-- url     : https://prove2.me/theorems/bd531838-17e6-5e32-a115-799aea0b8baf
-- title:
--   Twist Char: exists proj
-- statement:
--   The Twist Char construction uses the exists proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsTwistCharacterUnitsModSpecialIdeal.lean#L22-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsTwistCharacterUnitsModSpecialIdeal.lean#L22-L152

import Mathlib
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_a3.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsRootNear
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousCharacterFiniteOrderIntegralUnits
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_40.hex_01.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsTwistCharacterUnitsModSpecialIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.FinalJoin GlobalTheory.CompRat
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwistChar

theorem GlobalTheory.TwistChar.exists_proj {O S : Type} [CommRing O] [CommRing S] (ι : O →+* S) (bar : O →+* O) (c : S →+* S)
    (hbar : ∀ a, bar (bar a) = a) (hcc : ∀ z, c (c z) = z) (hc : ∀ a, c (ι a) = ι (bar a))
    (M p : ℕ) (hMp : p.Coprime M) (I : Ideal O) (hI : I * I.map bar = Ideal.span {(p : O)})
    (hII : I ⊔ I.map bar = ⊤)
    (hlift : ∀ b b' k : S, b * b' = 1 + ((M * p : ℕ) : S) * k → ∃ y : Sˣ, ∃ w, (y : S) = b + ((M * p : ℕ) : S) * w)
    (hdense : ∀ z : S, ∃ a w, z = ι a + p * w)
    (hcon : ∀ (a : O) (w : S), ι a = p * w → ∃ a', a = p * a') :
    ∃ π : S →+* O ⧸ I, (∀ z a, z - ι a ∈ I.map ι → π z = Ideal.Quotient.mk I a) ∧
      (∀ u : (O ⧸ I)ˣ, ∃ x : Sˣ, (x : S) * c x = 1 ∧ (∃ w, (x : S) - 1 = M * w) ∧ π x = u) ∧
      ∀ x : S, x * c x = 1 → (∃ w, x - 1 = M * w) → π x = 1 → ∃ w, x - 1 = ((M * p : ℕ) : S) * w := by sorry
