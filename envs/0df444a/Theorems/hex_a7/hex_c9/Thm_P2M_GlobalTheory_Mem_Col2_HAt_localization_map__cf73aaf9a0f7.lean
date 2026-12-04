-- Prove2me | Theorems.hex_a7.hex_c9.Thm_P2M_GlobalTheory_Mem_Col2_HAt_localization_map__cf73aaf9a0f7
-- name    : P2M_GlobalTheory_Mem_Col2_HAt_localization_map__cf73aaf9a0f7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:44:27.850914+00:00
-- url     : https://prove2.me/theorems/a7c93cfc-8f56-50f0-af65-686a88f47259
-- title:
--   P2 M Global Theory Mem Col2 HAt localization map  cf73aaf9a0f7: P2 M Global Theory Mem Col2 HAt localization map  cf73aaf9a0f7
-- statement:
--   The P2 M Global Theory Mem Col2 HAt localization map  cf73aaf9a0f7 construction uses the P2 M Global Theory Mem Col2 HAt localization map  cf73aaf9a0f7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemSmulLk.lean#L405-L419
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemSmulLk.lean#L405-L419

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_aa.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmulLk
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_70.hex_e1.Thm_P2M_Formalism_BasicNotions_SkeletonIndexLemmas_localization_map__65f7b521f7c8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.HAt
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} (A : AtTTied u) (P : ∀ i hi, LvTied u A i hi)
variable {e : (D.mem u).A.vT ≃ {v : HeightOneSpectrum (𝓞 D.host.F) // (((D.mem u).A.T : ℕ) : 𝓞 D.host.F) ∈ v.asIdeal}}
  {eF : ∀ v : (D.mem u).A.vT, (D.mem u).A.Fv v ≃+* (𝓞 D.host.F ⧸ (e v).1.asIdeal)}

theorem P2M_GlobalTheory_Mem_Col2_HAt_localization_map__cf73aaf9a0f7 {i : ℕ} (hi : i ≤ D.R.m) (q : Ideal (𝓞 D.host.E)) [q.IsPrime] (L : Submodule (𝓞 D.host.E) (D.sp.X i).V) :
    (Formalism.HermitianLatticesTheory.localization₂ q L).map ((crdN D i hi : (D.sp.X i).V →ₗ[D.host.E] (Fin (D.R.N i) → D.host.E)).restrictScalars (𝓞 D.host.E)) =
      Formalism.HermitianLatticesTheory.localization₂ q (L.map ((crdN D i hi : (D.sp.X i).V →ₗ[D.host.E] (Fin (D.R.N i) → D.host.E)).restrictScalars (𝓞 D.host.E))) := by sorry

alias «GlobalTheory».«Mem».«Col2».«HAt».«localization_map₂» := P2M_GlobalTheory_Mem_Col2_HAt_localization_map__cf73aaf9a0f7
