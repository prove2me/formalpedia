-- Prove2me | Theorems.hex_ae.hex_a9.Thm_GlobalTheory_EtaleAtDescent_mem_etaleLocus_of_flat
-- name    : GlobalTheory.EtaleAtDescent.mem_etaleLocus_of_flat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:07:30.715242+00:00
-- url     : https://prove2.me/theorems/aea9db0b-29f0-5489-bee4-e3a19d5eebb1
-- title:
--   Etale At Descent: mem etale Locus of flat
-- statement:
--   The Etale At Descent construction uses the mem etale Locus of flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleNhdsAffineSpaceMapOfFlatBaseChange.lean#L46-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleNhdsAffineSpaceMapOfFlatBaseChange.lean#L46-L79

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_ef.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleNhdsAffineSpaceMapOfFlatBaseChange
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.EtaleAtDescent
open TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem GlobalTheory.EtaleAtDescent.mem_etaleLocus_of_flat {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]
    [Module.Flat A C] (Q : PrimeSpectrum (C ⊗[A] B)) (hQ : Q ∈ Algebra.etaleLocus C (C ⊗[A] B)) :
    PrimeSpectrum.comap (algebraMap B (C ⊗[A] B)) Q ∈ Algebra.etaleLocus A B := by sorry
