-- Prove2me | Theorems.hex_57.hex_3f.Thm_Formalism_L2_NCov_coeff_prod_mem
-- name    : Formalism.L2.NCov.coeff_prod_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:22:14.771417+00:00
-- url     : https://prove2.me/theorems/573fb75f-a6f0-5dd1-b054-078718e3295b
-- title:
--   NCov: coeff prod mem
-- statement:
--   The NCov construction uses the coeff prod mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverStdB.lean#L35-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverStdB.lean#L35-L45

import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_c2.hex_30.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAct
import Definitions.hex_f7.hex_a7.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverPoly
import Definitions.hex_50.hex_e5.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverVal
import Definitions.hex_56.hex_38.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStdB
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain Module Module.End Polynomial
open Formalism Formalism.L2 Formalism.L2.NCov

theorem Formalism.L2.NCov.coeff_prod_mem {R : Type*} [CommRing R] (S : Subring R) (s : Multiset R) (hs : ∀ μ ∈ s, μ ∈ S) (n : ℕ) :
    ((s.map fun μ => X - C μ).prod).coeff n ∈ S := by sorry
