-- Prove2me | Theorems.hex_a9.hex_35.Thm_GlobalTheory_compan_fg
-- name    : GlobalTheory.compan_fg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T17:03:49.194366+00:00
-- url     : https://prove2.me/theorems/a9356b69-ff66-51eb-8213-1591e7600742
-- title:
--   Global Theory: compan fg
-- statement:
--   The Global Theory construction uses the compan fg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CompanionHermitianLatticeFg.lean#L75-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CompanionHermitianLatticeFg.lean#L75-L82

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_ba.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ImportsRest
import Definitions.hex_d9.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompanionHermitianLatticeFg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
open GlobalTheory
open GlobalTheory.CompanFG

theorem GlobalTheory.compan_fg {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
    (sp : Spaces R F E) {N : ℕ} (J : Matrix (Fin N) (Fin N) E) (hJ : IsUnit J.det) (a : 𝓞 E)
    (Lb : Submodule (𝓞 E) (Fin N → E)) (hfg : Lb.FG) (hsp : Submodule.span E (Lb : Set (Fin N → E)) = ⊤) :
    (compan (sp := sp) J a Lb).FG := by sorry
