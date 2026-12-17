-- Prove2me | Theorems.hex_65.hex_3f.Thm_PositivityTheory_Rg_BcB_F_RS_JetMatrixAlgebra_embT_cw
-- name    : PositivityTheory.Rg.BcB.F.RS.JetMatrixAlgebra.embT_cw
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:21:05.0132+00:00
-- url     : https://prove2.me/theorems/653ff8fa-3219-5226-9949-899e9c956f14
-- title:
--   Jet Matrix Algebra: emb T cw
-- statement:
--   The Jet Matrix Algebra construction uses the emb T cw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/LocalSeparation/SaturationTransportPair.lean#L113-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/LocalSeparation/SaturationTransportPair.lean#L113-L118

import Definitions.hex_fa.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ReadMod
import Definitions.hex_00.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsNormalisedOfDualIsConj
import Definitions.hex_28.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSatGLOfInvT
import Definitions.hex_81.hex_ba.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalSeparation_SaturationTransportPair
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun Formalism.L2.Host
open PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.RS
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open GlobalTheory.LFun.ConjPlace (dGL apply_heckeVec_shift Tj_shift_self satEig_inv_mul satEig_zero Tj_invT map_mem_Ov_iff
  mem_iff_invT dGL_comm)
open PositivityTheory.Rg.BcB.F.RS.JetMatrixAlgebra
open GlobalTheory.ThetaSatake
variable (x : Pl E) (n : ℕ)

theorem PositivityTheory.Rg.BcB.F.RS.JetMatrixAlgebra.embT_cw (g : GLw n (cw x)) :
    embT n (cw x) g = embW n x (PhiU n (x.adicCompletion E) *
      GlobalTheory.LFun.ConjPlace.invT (cloc x) n g * (PhiU n (x.adicCompletion E))⁻¹) := by sorry
