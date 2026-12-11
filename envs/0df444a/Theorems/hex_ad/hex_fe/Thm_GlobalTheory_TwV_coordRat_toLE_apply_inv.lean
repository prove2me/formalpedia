-- Prove2me | Theorems.hex_ad.hex_fe.Thm_GlobalTheory_TwV_coordRat_toLE_apply_inv
-- name    : GlobalTheory.TwV.coordRat_toLE_apply_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T16:34:42.516742+00:00
-- url     : https://prove2.me/theorems/adfe48ff-c959-5d25-a963-536735ee0e68
-- title:
--   Tw V: coord Rat to LE apply inv
-- statement:
--   The Tw V construction uses the coord Rat to LE apply inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OrthonormalChangeIntertwinesRationalIsometries.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OrthonormalChangeIntertwinesRationalIsometries.lean#L21-L22

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_2a.hex_74.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrthonormalChangeIntertwinesRationalIsometries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
noncomputable section
open GlobalTheory GlobalTheory.TwV
open scoped TensorProduct
variable {E : Type} [Field E] [NumberField E] [StarRing E] {N : ℕ}

theorem GlobalTheory.TwV.coordRat_toLE_apply_inv (g : GL (Fin N) E) (v : Fin N → E) : toLE g (toLE g⁻¹ v) = v := by sorry
