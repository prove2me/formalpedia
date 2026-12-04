-- Prove2me | Theorems.hex_b6.hex_f7.Thm_GlobalTheory_PtLocalEig_jointKer_fin_finrank
-- name    : GlobalTheory.PtLocalEig.jointKer_fin_finrank
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:02:37.982414+00:00
-- url     : https://prove2.me/theorems/b6f70912-b1ae-5546-b612-2c31d0f6b85e
-- title:
--   Pt Local Eig: joint Ker fin finrank
-- statement:
--   The Pt Local Eig construction uses the joint Ker fin finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankJointEigenspaceCoefficientFieldComplex.lean#L13-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankJointEigenspaceCoefficientFieldComplex.lean#L13-L49

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_36.hex_6c.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverThm
import Definitions.hex_f7.hex_a7.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverPoly
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_47.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankJointEigenspaceCoefficientFieldComplex
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.PtLocalEig

theorem GlobalTheory.PtLocalEig.jointKer_fin_finrank {K C : Type} [Field K] [Field C] (φ : K →+* C) {ι : Type} [Fintype ι] {G : Type}
    (Mg : G → Matrix ι ι K) (s : Finset G) :
    Module.finrank K ↥(⨅ g ∈ s, LinearMap.ker (Matrix.mulVecLin (Mg g))) =
      Module.finrank C ↥(⨅ g ∈ s, LinearMap.ker (Matrix.mulVecLin ((Mg g).map φ))) := by sorry
