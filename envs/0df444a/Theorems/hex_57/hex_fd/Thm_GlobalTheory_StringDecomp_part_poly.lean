-- Prove2me | Theorems.hex_57.hex_fd.Thm_GlobalTheory_StringDecomp_part_poly
-- name    : GlobalTheory.StringDecomp.part_poly
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:22:08.577611+00:00
-- url     : https://prove2.me/theorems/57fdf545-59c4-5baa-a4f0-7085d872f1b4
-- title:
--   String Decomp: part poly
-- statement:
--   The String Decomp construction uses the part poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SixthDecomposition.lean#L202-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SixthDecomposition.lean#L202-L213

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_5e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AwayRepIsoLoc
import Definitions.hex_21.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyEqOfEqOnDense
import Definitions.hex_b6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsHeckeGaloisQOfIsHeckeGalois
import Definitions.hex_48.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SixthDecomposition
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
open GlobalTheory GlobalTheory.StringDecomp
open Formalism.MainNotions.SumRepresentations.At Topology
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}

theorem GlobalTheory.StringDecomp.part_poly (i : N.Loc) (w : PlE H) (hl : w ∉ placesOver H.E (N.l i)) (B : ValuationSubring N.Om)
    (σ : G H.E N.Om) (hB : IsPlaceOver (F := H.E) B w) (hσ : IsFrob (F := H.E) B (normV w) σ)
    (p : Part A.CG) (ρ : G H.E N.Om →* GL (Fin p.a) (Qbar (N.l i))) (s0 : ℝ)
    (hcρ : Continuous fun g => ((ρ g : GL _ _) : Matrix (Fin p.a) (Fin p.a) (Qbar (N.l i))))
    (hρ : A.wdOf i ρ w = A.lpTw (A.locG p.π w) (((p.d : ℝ) - 1) / 2 + s0)) (u : Qbar (N.l i))
    (hu : (A.iotaQC i).toRingHom u = (((normV w : ℕ) : ℂ))⁻¹) (hun : A.unr (spehLoc N A p w)) :
    (∏ j ∈ Finset.range p.d, ((ρ σ : GL _ _) : Matrix (Fin p.a) (Fin p.a) (Qbar (N.l i))).charpoly.scaleRoots
        (u ^ j)).map (A.iotaQC i).toRingHom =
      ((A.frobEig (A.lpTw (spehLoc N A p w) s0)).map fun α => X - C α).prod := by sorry
