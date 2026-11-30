-- Prove2me | Theorems.hex_85.hex_40.Thm_GlobalTheory_SnMass_SkewVol_dom_of_basis
-- name    : GlobalTheory.SnMass.SkewVol.dom_of_basis
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:05:21.27326+00:00
-- url     : https://prove2.me/theorems/85403d6f-e055-5993-ba86-601e5655760e
-- title:
--   Skew Vol: dom of basis
-- statement:
--   The Skew Vol construction uses the dom of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SkewLatticeInverseDifferentPowCovolume.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SkewLatticeInverseDifferentPowCovolume.lean#L23-L30

import Mathlib
import Definitions.hex_21.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImV
import Definitions.hex_99.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdFundamentalDomainOfExtensionStatement
import Definitions.hex_56.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AddFundamentalDomainMeasureEqOfCountableStatement
import Definitions.hex_8b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFundamentalDomainSndOfTwoSmulMemStatement
import Definitions.hex_9d.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMixedSpaceReImCoordsTotallyComplexStatement
import Definitions.hex_44.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FractionalIdealBasisTransportMeasurePreservingStatement
import Definitions.hex_d8.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCmExtensionMixedSpaceRealCoordsStatement
import Definitions.hex_ec.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AbsDiscrEqSqOfUnramifiedCmExtensionStatement
import Definitions.hex_da.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AbsNormInverseDifferentIdealPowEqDiscrStatement
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemInverseDifferentIdealPowRealIffUnramifiedCmStatement
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddConjEqOneOfFormallyUnramifiedStatement
import Definitions.hex_c6.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmExtensionConjMemInverseDifferentIdealPowStatement
import Definitions.hex_b7.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ScaledSkewLatticeFundamentalDomainOfImaginaryParStatement
import Definitions.hex_8c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeQuotientOfRealIdentityStatement
import Definitions.hex_72.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SkewLatticeInverseDifferentPowCovolume
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.SkewVol

theorem GlobalTheory.SnMass.SkewVol.dom_of_basis {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {ι : Type} [Finite ι]
    (b : Module.Basis ι ℝ W) (v : W) :
    ∃! l, l ∈ (Submodule.span ℤ (Set.range b) : Set W) ∧ v + l ∈ ZSpan.fundamentalDomain b := by sorry
