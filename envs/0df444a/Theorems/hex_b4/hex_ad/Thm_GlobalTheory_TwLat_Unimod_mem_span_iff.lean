-- Prove2me | Theorems.hex_b4.hex_ad.Thm_GlobalTheory_TwLat_Unimod_mem_span_iff
-- name    : GlobalTheory.TwLat.Unimod.mem_span_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:30:12.637622+00:00
-- url     : https://prove2.me/theorems/b4adeaaf-605a-5f6a-9df5-31fc9444a37d
-- title:
--   Unimod: mem span iff
-- statement:
--   The Unimod construction uses the mem span iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedNormIntegralIffLatticeUnimodular.lean#L68-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedNormIntegralIffLatticeUnimodular.lean#L68-L72

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMat
import Definitions.hex_4d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedNormIntegralIffLatticeUnimodular
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.TwLat
open Formalism.UG
open GlobalTheory.TwLat.Unimod
variable {K : GlobalTheory.UnitLemma.UQ} (B : GlobalTheory.UnitLemma.InvAlg K)

theorem GlobalTheory.TwLat.Unimod.mem_span_iff {m : ℕ} (v : Fin m → B.A) (z : B.A) :
    z ∈ Submodule.span K.O (Set.range v) ↔
      ∃ o : Fin m → K.O, ∑ k, (algebraMap K.O K.E (o k)) • v k = z := by sorry
