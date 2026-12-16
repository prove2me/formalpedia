-- Prove2me | Theorems.hex_5c.hex_1b.Thm_GlobalTheory_TwV_AwayCpl_RhoOne_redGL_eq_one_of_cong
-- name    : GlobalTheory.TwV.AwayCpl.RhoOne.redGL_eq_one_of_cong
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T17:10:57.14994+00:00
-- url     : https://prove2.me/theorems/5c1b5967-d760-5134-85e1-ebda0ba7d663
-- title:
--   Rho One: red GL eq one of cong
-- statement:
--   The Rho One construction uses the red GL eq one of cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TameLocalCharacterDetCongruentOneEqOne.lean#L12-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TameLocalCharacterDetCongruentOneEqOne.lean#L12-L35

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Definitions.hex_cd.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameLocalCharacterDetCongruentOneEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV Formalism.UG
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.AwayCpl GlobalTheory.TwV.AwayCpl.RhoOne
open GlobalTheory.TopStep

theorem GlobalTheory.TwV.AwayCpl.RhoOne.redGL_eq_one_of_cong {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {P : HeightOneSpectrum (𝓞 E)}
    (D : ℕ) (hD : 1 ≤ D) (k : GLint E n P)
    (hk : ∀ s l, IntAt P ((((qOf P : ℕ) : E) ^ D)⁻¹ * (k.1 (Pi.single s 1) l - (Pi.single s 1 : Sp E n) l))) :
    redGL n P k = 1 := by sorry
