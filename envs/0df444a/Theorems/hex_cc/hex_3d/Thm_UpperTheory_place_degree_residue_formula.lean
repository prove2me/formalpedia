-- Prove2me | Theorems.hex_cc.hex_3d.Thm_UpperTheory_place_degree_residue_formula
-- name    : UpperTheory.place_degree_residue_formula
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T06:49:32.156646+00:00
-- url     : https://prove2.me/theorems/cc3d96b6-1577-5b52-a9a0-d3eccfc5bffd
-- title:
--   Upper Theory: place degree residue formula
-- statement:
--   The Upper Theory construction uses the place degree residue formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/PlaceDegreeResidueFormula.lean#L56-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/PlaceDegreeResidueFormula.lean#L56-L98

import Mathlib
import Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount
import Definitions.hex_1f.hex_bb.Def_Development_AutomorphicArithmetic_LocalEmbeddings_VertCmp
import Definitions.hex_2c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_OrdFracEqValuationInvOfIsLocalization
import Definitions.hex_52.hex_1a.Def_Development_AutomorphicArithmetic_DivisorFrames_PlaceDegreeResidueFormula
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing NumberField IsDedekindDomain GlobalTheory.ValCount GlobalTheory.VertCmp
open scoped Classical

theorem UpperTheory.place_degree_residue_formula :
    ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (p : ℕ) [Fact p.Prime], (p : 𝓞 F) ∈ v.asIdeal → ∀ (F' : Type) [Field F'] [NumberField F'] (ε : F →+* F') (O : ValuationSubring F') [IsDiscreteValuationRing O] [CharP (ResidueField O) p] (b : 𝓞 F →+* O), IsUp v ε O b → IsDiscreteValuationRing (O.comap ε) ∧ placeDeg p v * (vdeg ε O : ℝ) = (vord (O.comap ε) (p : F) : ℝ) * (resDeg O p : ℝ) := by sorry
