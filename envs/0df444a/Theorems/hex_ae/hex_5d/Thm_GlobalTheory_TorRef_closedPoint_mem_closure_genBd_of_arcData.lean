-- Prove2me | Theorems.hex_ae.hex_5d.Thm_GlobalTheory_TorRef_closedPoint_mem_closure_genBd_of_arcData
-- name    : GlobalTheory.TorRef.closedPoint_mem_closure_genBd_of_arcData
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T09:24:44.732324+00:00
-- url     : https://prove2.me/theorems/ae5dbf04-afa8-5354-b795-c92080a1df00
-- title:
--   Tor Ref: closed Point mem closure gen Bd of arc Data
-- statement:
--   The Tor Ref construction uses the closed Point mem closure gen Bd of arc Data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ArcDataClosedPoint.lean#L11-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ArcDataClosedPoint.lean#L11-L56

import Mathlib
import Definitions.hex_de.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SysExOfPol
import Definitions.hex_4e.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_LatticeModelCharts
import Definitions.hex_eb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArcDataClosedPoint
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.TorRef
open GlobalTheory GlobalTheory.TorRef

theorem GlobalTheory.TorRef.closedPoint_mem_closure_genBd_of_arcData : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (Z : Model Xo c (algebraMap (𝓞 c.F) c.F)), Z.N4 → ∀ (T : CDVR) (b : 𝓞 c.F →+* T.V) (ϖ : T.V) (a : ArcIn D l (algebraMap (𝓞 c.F) c.F) T.V b) (y : Sp T.V ⟶ Z.X), Irreducible ϖ → y ≫ Z.s = spMap b → Set.range (jK T.V ≫ y) ⊆ Set.range Z.j → Z.HasArcData a (Ideal.span {ϖ}) (RingHom.id T.V) ϖ y → y (closedPoint T.V) ∈ closure (genι Z '' (genBd Z : Set (gen Z))) := by sorry
