-- Prove2me | Theorems.hex_d2.hex_54.Thm_GlobalTheory_MuBlock_frobEig_isoLoc
-- name    : GlobalTheory.MuBlock.frobEig_isoLoc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:56:24.363155+00:00
-- url     : https://prove2.me/theorems/d2547453-2c66-5520-8be1-94e35e0e94bb
-- title:
--   Mu Block: frob Eig iso Loc
-- statement:
--   The Mu Block construction uses the frob Eig iso Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedMuPartInBaseChange.lean#L35-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedMuPartInBaseChange.lean#L35-L47

import Mathlib
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_71.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitBCOfGalIso
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_b8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedFrobeniusEigenUnitStatement
import Definitions.hex_50.hex_56.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SegmentEigenvalueSumFormulaStatement
import Definitions.hex_3a.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedMuPartInBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.MuBlock
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)

theorem GlobalTheory.MuBlock.frobEig_isoLoc (Pa : List (Part A.CG)) (w : PlE H) (h : ∀ p ∈ Pa, A.unr (A.locG p.π w)) :
    A.unr (isoLoc N A Pa w) ∧ A.frobEig (isoLoc N A Pa w) =
      (Pa.map fun p => ((List.range p.d).map fun k => (A.frobEig (A.locG p.π w)).map
        (· * ((normV w : ℕ) : ℂ) ^ (((((p.d : ℝ) - 1) / 2 - (k : ℝ) : ℝ)) : ℂ))).sum).sum := by sorry
