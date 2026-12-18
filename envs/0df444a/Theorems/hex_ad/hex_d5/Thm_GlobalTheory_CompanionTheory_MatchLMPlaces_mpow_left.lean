-- Prove2me | Theorems.hex_ad.hex_d5.Thm_GlobalTheory_CompanionTheory_MatchLMPlaces_mpow_left
-- name    : GlobalTheory.CompanionTheory.MatchLMPlaces.mpow_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:17:05.940491+00:00
-- url     : https://prove2.me/theorems/add5b4f4-679e-50ac-95fc-2d7f8c72dbe5
-- title:
--   Match LMPlaces: mpow left
-- statement:
--   The Match LMPlaces construction uses the mpow left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatchingSecondBlockOf.lean#L210-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatchingSecondBlockOf.lean#L210-L229

import Mathlib
import Definitions.hex_55.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviMatchingWords_MatchLM
import Definitions.hex_fb.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactMaximalPairPlace
import Definitions.hex_d3.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermLocallyConstant
import Definitions.hex_0a.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteUnitaryMultiplication
import Definitions.hex_93.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DoubleCosetMultiplication
import Definitions.hex_73.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingTransferOf
import Definitions.hex_a3.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermMultiplicative
import Definitions.hex_ad.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocMIterateDiag
import Definitions.hex_dd.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalOneOfLocalAlgebra
import Definitions.hex_88.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingSecondBlockOf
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
open NumberField IsDedekindDomain
open GlobalTheory.BCT GlobalTheory.UnitaryBC PositivityTheory.Rg.Bc.ArchbcB.B
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MatchLMPlaces
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.MLM PositivityTheory.Rg.BcB.G8
open PositivityTheory.Rg.BcN.F2 (mconv phi3 gconv leviOf IsHk)
open PositivityTheory.Rg.BcB.F.Eig (lconv)
open PositivityTheory.Rg.BcB.F.U (lpow lone)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable (d : LocData E n) {a : ℕ} (ha : a ≤ n) {w : Pl E}

theorem GlobalTheory.CompanionTheory.MatchLMPlaces.mpow_left (hd : d.Ok) (hS : w ∈ d.S₀) (k : ℕ) {x y : GLw n w} (hx : x ∈ d.X w) (hy : y ∈ d.X w)
    {l : GLw a w × GLw (n - a) w} (hl : l ∈ leviOf (Nat.add_sub_of_le ha) w (d.K' w)) (m : GLw a w × GLw (n - a) w) :
    MS.mpow (d.X w) (phi3 (Nat.add_sub_of_le ha) w (d.e w)) k x y (l * m) =
      MS.mpow (d.X w) (phi3 (Nat.add_sub_of_le ha) w (d.e w)) k x y m := by sorry
