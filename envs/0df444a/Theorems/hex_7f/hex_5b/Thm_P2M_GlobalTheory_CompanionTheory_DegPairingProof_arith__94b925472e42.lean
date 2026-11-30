-- Prove2me | Theorems.hex_7f.hex_5b.Thm_P2M_GlobalTheory_CompanionTheory_DegPairingProof_arith__94b925472e42
-- name    : P2M_GlobalTheory_CompanionTheory_DegPairingProof_arith__94b925472e42
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:07:41.343712+00:00
-- url     : https://prove2.me/theorems/7f5b3059-a83e-5802-ad75-3bcebf6a478f
-- title:
--   P2 M Global Theory Companion Theory Deg Pairing Proof arith  94b925472e42: P2 M Global Theory Companion Theory Deg Pairing Proof arith  94b925472e42
-- statement:
--   The P2 M Global Theory Companion Theory Deg Pairing Proof arith  94b925472e42 construction uses the P2 M Global Theory Companion Theory Deg Pairing Proof arith  94b925472e42 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L526-L532
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L526-L532

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_58.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreePairingIdentity
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key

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
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegPairingProof
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_DegPairingProof_arith__94b925472e42 (n b K S₁ S₂ D₁ D₂ : ℝ) (hn : 0 ≤ n) (hb0 : 0 ≤ b) (hb : b ≤ n) (hK : 0 ≤ K) (h₁ : 0 ≤ S₁)
    (h₂ : 0 ≤ S₂) (key : 2 * (D₁ - D₂) ≤ b * (K + S₂)) : D₁ ≤ D₂ + n * (K + 1) * (1 + (S₁ + S₂)) := by sorry

alias «GlobalTheory».«CompanionTheory».«DegPairingProof».«arith₁» := P2M_GlobalTheory_CompanionTheory_DegPairingProof_arith__94b925472e42
