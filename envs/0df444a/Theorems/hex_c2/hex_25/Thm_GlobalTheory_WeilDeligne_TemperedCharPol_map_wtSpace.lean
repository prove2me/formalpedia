-- Prove2me | Theorems.hex_c2.hex_25.Thm_GlobalTheory_WeilDeligne_TemperedCharPol_map_wtSpace
-- name    : GlobalTheory.WeilDeligne.TemperedCharPol.map_wtSpace
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T21:00:24.823996+00:00
-- url     : https://prove2.me/theorems/c2250db6-0bab-5f30-92d7-f311989d4596
-- title:
--   Tempered Char Pol: map wt Space
-- statement:
--   The Tempered Char Pol construction uses the map wt Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsComplOfTempered.lean#L35-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsComplOfTempered.lean#L35-L43

import Definitions.hex_c2.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsWeight
import Definitions.hex_40.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_Imports
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_d8.hex_d9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__GelfandKazhdanDual_95b1c2ca7179b087
import Definitions.hex_93.hex_16.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterAboveIff_a748025deecfa075
import Definitions.hex_fd.hex_be.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__AlgebraicCharacterWD_071add0eb4a887ba
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_39.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolarizedTwistAbsPow
import Definitions.hex_e5.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilRepEquivOfCharpolyEq
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_51.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPurePairIffMonodromyFiltration
import Definitions.hex_4f.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TemperedWeightSpaceBoundStatement
import Definitions.hex_5d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneWeightSpaceStableStatement
import Definitions.hex_16.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightFiltrationStrandDecompositionStatement
import Definitions.hex_bc.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimitiveStrandComplementLefschetzStatement
import Definitions.hex_7a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneDirectSumOfComplStatement
import Definitions.hex_60.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TemperedTopWeightStrandStatement
import Definitions.hex_0b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TemperedOfTemperedLpSumStatement
import Definitions.hex_ae.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsComplOfTempered
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.Published
noncomputable section
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.TemperedCharPol
open GlobalTheory.WeilDeligne.PrimDecomp Module
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}

theorem GlobalTheory.WeilDeligne.TemperedCharPol.map_wtSpace {V V' : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V'] (a : WDRep h V) (b : WDRep h V')
    (e : V ≃ₗ[ℂ] V') (he : ∀ σ v, e (a.ρ σ v) = b.ρ σ (e v)) (k : ℤ) :
    (wtSpace a k).map (e : V →ₗ[ℂ] V') = wtSpace b k := by sorry
