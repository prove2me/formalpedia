-- Prove2me | Theorems.hex_c1.hex_18.Thm_GlobalTheory_OmegaHT_Bundle_linearIndependent_of_smul_mem
-- name    : GlobalTheory.OmegaHT.Bundle.linearIndependent_of_smul_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T00:51:53.880146+00:00
-- url     : https://prove2.me/theorems/c118b8f2-2b3b-5bdf-8e40-722354385072
-- title:
--   Bundle: linear Independent of smul mem
-- statement:
--   The Bundle construction uses the linear Independent of smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaBundleOfLinkSpanGlue.lean#L22-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaBundleOfLinkSpanGlue.lean#L22-L33

import Mathlib
import Definitions.hex_b1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutsSecOfIsLat
import Definitions.hex_88.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UltrametricCoefficientBound
import Definitions.hex_bf.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBundleOfLinkSpanGlue
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_97.hex_12.Thm_GlobalTheory_ChainPts_FrameNorm_norm_le_one_iff
import Theorems.hex_5b.hex_61.Thm_GlobalTheory_ChainPts_FrameNorm_norm_valF_le_one
import Theorems.hex_f6.hex_0b.Thm_GlobalTheory_ChainPts_FrameNorm_valF_eq_valHom
import Theorems.hex_c4.hex_0c.Thm_GlobalTheory_ChainPts_FrameNorm_valHom_resG
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory.LineNorm (IsTanBasis)
open GlobalTheory.Twist (resM resM_resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory.OmegaHT
open GlobalTheory.VB (IsFrame)
open GlobalTheory GlobalTheory.OmegaHT GlobalTheory.OmegaHT.Bundle
open GlobalTheory.ChainPts.FrameNorm (valHom valF_eq_valHom valHom_resG norm_valF_le_one norm_le_one_iff)

theorem GlobalTheory.OmegaHT.Bundle.linearIndependent_of_smul_mem {R M : Type} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M] {r : ℕ}
    (b : Module.Basis (Fin r) R M) (η : Fin r → M) {c : R} (hc : c ≠ 0)
    (h : ∀ i, c • b i ∈ Submodule.span R (Set.range η)) : LinearIndependent R η := by sorry
