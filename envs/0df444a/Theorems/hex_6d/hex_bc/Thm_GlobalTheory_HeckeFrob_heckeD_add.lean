-- Prove2me | Theorems.hex_6d.hex_bc.Thm_GlobalTheory_HeckeFrob_heckeD_add
-- name    : GlobalTheory.HeckeFrob.heckeD_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T22:53:07.921723+00:00
-- url     : https://prove2.me/theorems/6dbce094-5aa2-5816-9e5b-842c4ff4c825
-- title:
--   Hecke Frob: hecke D add
-- statement:
--   The Hecke Frob construction uses the hecke D add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SphericalVectorFixedLocal.lean#L32-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SphericalVectorFixedLocal.lean#L32-L55

import Mathlib
import Definitions.hex_da.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InfOfNodupAlg
import Definitions.hex_63.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceLocalComponentExistsUniqueClassStatement
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Definitions.hex_82.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjSplit
import Definitions.hex_c2.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AutRepIsotypicSplitPlaceLocalComponentStatement
import Definitions.hex_70.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceFixedVectorSumSphericalImagesStatement
import Definitions.hex_c4.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceHeckeOperatorEigenvalueConjSphericalStatement
import Definitions.hex_7e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteHeckeDoubleCosetCosetsAtSplitPlaceStatement
import Definitions.hex_04.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SphericalVectorFixedLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting
  NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.HeckeFrob

theorem GlobalTheory.HeckeFrob.heckeD_add (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) {W : Type} [AddCommGroup W]
    [Module ℂ W] (J : Subgroup (GAf L n)) (Dset : Set (GAf L n))
    (hfin : ((fun x : GAf L n => (x : GAf L n ⧸ J)) '' Dset).Finite) (f f' : GAf L n → W) :
    NG.heckeD J Dset (f + f') = NG.heckeD J Dset f + NG.heckeD J Dset f' := by sorry
