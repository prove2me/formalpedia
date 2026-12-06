-- Prove2me | Theorems.hex_bb.hex_31.Thm_GlobalTheory_BCT_GeoFin_exists_support_of_stTw2_ne_zero
-- name    : GlobalTheory.BCT.GeoFin.exists_support_of_stTw2_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:21:45.80661+00:00
-- url     : https://prove2.me/theorems/bb31b354-94bc-5b81-ad45-785662813847
-- title:
--   Geo Fin: exists support of st Tw2 ne zero
-- statement:
--   The Geo Fin construction uses the exists support of st Tw2 ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSupportOfStTw2NeZero.lean#L31-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSupportOfStTw2NeZero.lean#L31-L39

import Mathlib
import Definitions.hex_d3.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeLevelFamilyIff
import Definitions.hex_3a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableTwistedOrbitalProduct
import Definitions.hex_bc.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableTwistedOrbitalUnitAlmostAllStatement
import Definitions.hex_d2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroOfTwOrbNeZero
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_21.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactSetCharPolyCoeffBounded
import Definitions.hex_f3.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCharPolyCoeffBounded
import Definitions.hex_28.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticPolynomialsBoundedFinite
import Definitions.hex_e9.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSupportOfStTw2NeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open scoped Classical TensorProduct
open GlobalTheory.BCT
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.GeoFin
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.BCT.GeoFin.exists_support_of_stTw2_ne_zero (a b : ℕ) (w : Pl E) (Q₁ Q₂ : (w.adicCompletion E)[X])
    (φ : GLw a w × GLw b w → ℂ) (h : stTw2 a b w Q₁ Q₂ φ ≠ 0) :
    ∃ y, φ y ≠ 0 ∧ (nrmL a w y.1).val.charpoly = Q₁ ∧ (nrmL b w y.2).val.charpoly = Q₂ := by sorry
