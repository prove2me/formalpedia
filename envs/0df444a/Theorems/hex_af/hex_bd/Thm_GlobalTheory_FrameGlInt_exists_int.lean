-- Prove2me | Theorems.hex_af.hex_bd.Thm_GlobalTheory_FrameGlInt_exists_int
-- name    : GlobalTheory.FrameGlInt.exists_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:11:15.648974+00:00
-- url     : https://prove2.me/theorems/afbd2f6b-4e09-54eb-871e-29071a7e437d
-- title:
--   Frame Gl Int: exists int
-- statement:
--   The Frame Gl Int construction uses the exists int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FrameGlInt.lean#L61-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FrameGlInt.lean#L61-L127

import Mathlib
import Definitions.hex_e3.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TwTransAlt
import Definitions.hex_86.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecoStabTrivial
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_68.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPointOfLastCoordinateDilationOnePrime
import Definitions.hex_d4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteAdeleIdempotentOfFMulSelf
import Definitions.hex_46.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryClassRepresentativesBijective
import Definitions.hex_07.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFiniteAdeleProjectionIntegralReduction
import Definitions.hex_1f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsVTOver
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
import Definitions.hex_8a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FrameGlInt
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_53.hex_1e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_reindex
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_32.hex_db.Thm_GlobalTheory_IsSymplecticBasis_reindex
import Theorems.hex_6c.hex_b7.Thm_GlobalTheory_Mass_UnimodLoc_gram
import Theorems.hex_cf.hex_76.Thm_GlobalTheory_Mem_Col2_Crd_Ortho_gram
import Theorems.hex_ca.hex_ab.Thm_GlobalTheory_MovedSplit_exists_int
import Theorems.hex_c9.hex_16.Thm_GlobalTheory_NabStab_exists_int
import Theorems.hex_0d.hex_55.Thm_GlobalTheory_NormSum_RepAt_exists_int
import Theorems.hex_41.hex_d2.Thm_GlobalTheory_PrincInLevel_exists_int
import Theorems.hex_f8.hex_c7.Thm_GlobalTheory_Segre_Embeds_reindex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SeeSaw GlobalTheory.LatPair GlobalTheory.SplitWeil
open GlobalTheory.Unf GlobalTheory.Grow GlobalTheory.FinPl ValuativeRel IsLocalRing GlobalTheory.AdForm
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FrameGlInt
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
set_option maxHeartbeats 1600000

theorem GlobalTheory.FrameGlInt.exists_int (p : SplitPt D k) {PP : Formalism.L2.DIV.Pl D.host.E} (he : Formalism.L2.NTheta.IsIdemAt p.e PP) (S : HSp D)
    {n : ℕ} (hn : S.rank = n) (hgram : S.gram.reindex (finCongr hn) (finCongr hn) = 1) {L : Lat S}
    (hL : ∀ z, z ∈ L ↔ z ∈ intVec D S.rank) (β : Frame p S (Fin S.rank)) {Λ : Submodule 𝒪[k] (Fin S.rank → k)}
    (hlat : β.IsLat L Λ) (g : GL (Fin S.rank) k) (hgl : g • Λ = Λ) :
    ∃ δ : GL (Fin n) (GlobalTheory.AdForm.EF D), δ.1 = GlobalTheory.AdForm.finM S hn (β.gl g) ∧
      δ ∈ Formalism.UG.UPts (sigD D) (1 : Matrix (Fin n) (Fin n) D.host.E) (FiniteAdeleRing (𝓞 D.host.F) D.host.F) ∧
      (∀ r r', δ.1 r r' ∈ Formalism.L2.Herm.intAf D.host.F D.host.E) ∧
      (∀ r r', (δ⁻¹).1 r r' ∈ Formalism.L2.Herm.intAf D.host.F D.host.E) := by sorry
