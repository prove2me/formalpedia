-- Prove2me | Theorems.hex_4c.hex_7f.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_adele_ext_73adc2e46d36
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_adele_ext_73adc2e46d36
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:43:24.524593+00:00
-- url     : https://prove2.me/theorems/4c7f92fb-6ec6-5007-a54d-18d1cb22a9ce
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore adele ext 73adc2e46d36: P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore adele ext 73adc2e46d36
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore adele ext 73adc2e46d36 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore adele ext 73adc2e46d36 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/UnitaryElementPrescribedBlocks.lean#L19-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/UnitaryElementPrescribedBlocks.lean#L19-L38

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_7c.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsDecompositionUnipotentLevi
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_3f.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_RealPtExHolds
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousKapSymm
import Definitions.hex_6f.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_UnitaryElementPrescribedBlocks
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_f7.hex_be.Thm_GlobalTheory_Doubling_adele_ext
import Theorems.hex_d9.hex_d8.Thm_GlobalTheory_PlaceIdem_adele_ext
import Theorems.hex_d3.hex_19.Thm_GlobalTheory_SplitScalar_adele_ext
import Theorems.hex_73.hex_25.Thm_GlobalTheory_UAut_TorusLevi_adele_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_adele_ext_73adc2e46d36 {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} (hθ : IsInfFam θ)
    {a b : AF D.host.F ⊗[D.host.F] D.host.E} (hf : finPart D a = finPart D b)
    (hc : ∀ τ, compHom θ τ a = compHom θ τ b) : a = b := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«UCore».«adele_ext» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_adele_ext_73adc2e46d36
