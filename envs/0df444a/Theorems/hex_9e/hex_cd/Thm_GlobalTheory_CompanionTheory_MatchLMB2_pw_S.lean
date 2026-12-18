-- Prove2me | Theorems.hex_9e.hex_cd.Thm_GlobalTheory_CompanionTheory_MatchLMB2_pw_S
-- name    : GlobalTheory.CompanionTheory.MatchLMB2.pw_S
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:13:37.270893+00:00
-- url     : https://prove2.me/theorems/9ecdbc1b-5549-559b-8132-7357f0244244
-- title:
--   Match LMB2: pw S
-- statement:
--   The Match LMB2 construction uses the pw S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PowersDiagonalAtTBlock.lean#L338-L368
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PowersDiagonalAtTBlock.lean#L338-L368

import Mathlib
import Definitions.hex_55.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviMatchingWords_MatchLM
import Definitions.hex_73.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingTransferOf
import Definitions.hex_dd.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalOneOfLocalAlgebra
import Definitions.hex_a3.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermMultiplicative
import Definitions.hex_ad.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocMIterateDiag
import Definitions.hex_fb.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactMaximalPairPlace
import Definitions.hex_20.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingIdentityOf
import Definitions.hex_a1.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowersDiagonalAtTBlock
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_22.hex_fa.Thm_GlobalTheory_NonGenericCompare_Match_hS
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F
open PositivityTheory.Rg.BcB.F.U (lpow lone)
open PositivityTheory.Rg.BcB.F.MLM (muAt MOk MatchLMB2)
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MatchLMB2
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.MatchLMB2.pw_S (d : LocData E n) {a : ℕ} (ha : a ≤ n) {w : Pl E} (hT : w ∉ d.T) (hS : w ∈ d.S₀) (k : ℕ) (x y : d.kap w) :
    (PositivityTheory.Rg.BcB.F.MLM.pw (d.betaL a ha) k).m w x y = fun m => chi (d.μ w) m *
      (((d.X w).card : ℂ)⁻¹ * MS.mpow (d.X w) (phi3 (Nat.add_sub_of_le ha) w (d.e w)) k x.1.2 y.1.2 m) := by sorry
