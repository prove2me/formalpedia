-- Prove2me | Theorems.hex_bf.hex_18.Thm_P2M_PositivityTheory_Rg_BcB_F_F0_cas_infOf_im__2407a64d1ad3
-- name    : P2M_PositivityTheory_Rg_BcB_F_F0_cas_infOf_im__2407a64d1ad3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T04:28:27.569795+00:00
-- url     : https://prove2.me/theorems/bf18b181-e95c-536a-9d30-0b3b87d9e76f
-- title:
--   P2 M Positivity Theory Rg Bc B F F0 cas inf Of im  2407a64d1ad3: P2 M Positivity Theory Rg Bc B F F0 cas inf Of im  2407a64d1ad3
-- statement:
--   The P2 M Positivity Theory Rg Bc B F F0 cas inf Of im  2407a64d1ad3 construction uses the P2 M Positivity Theory Rg Bc B F F0 cas inf Of im  2407a64d1ad3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/HyperbolicEntryBounds/ArchCas.lean#L32-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/HyperbolicEntryBounds/ArchCas.lean#L32-L47

import Definitions.hex_93.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameA
import Definitions.hex_fd.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_KernelDiagonalIntegrableOf
import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_e4.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SetLIntegralLeMulFd
import Definitions.hex_3d.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NontrivialInfinitePlaceOfUnramifiedStatement
import Definitions.hex_29.hex_c0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_HyperbolicEntryBounds_ArchCas
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.F0
open PositivityTheory.Rg.BcB.F
attribute [local instance] borelG borelF borelA

theorem P2M_PositivityTheory_Rg_BcB_F_F0_cas_infOf_im__2407a64d1ad3 {n : ℕ} (lam : Fin n → ℤ) : (cas (infOf lam)).im = 0 := by sorry

alias «PositivityTheory».«Rg».«BcB».«F».«F0».«cas_infOf_im'» := P2M_PositivityTheory_Rg_BcB_F_F0_cas_infOf_im__2407a64d1ad3
