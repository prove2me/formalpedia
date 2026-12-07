-- Prove2me | Theorems.hex_d7.hex_6e.Thm_GlobalTheory_Mem_ColTie_ipK_zOf
-- name    : GlobalTheory.Mem.ColTie.ipK_zOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:46:42.091932+00:00
-- url     : https://prove2.me/theorems/d76e5633-dcbc-5499-b352-ea854834ec16
-- title:
--   Col Tie: ip K z Of
-- statement:
--   The Col Tie construction uses the ip K z Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsEquivFormsTie.lean#L37-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsEquivFormsTie.lean#L37-L48

import Mathlib
import Definitions.hex_7f.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfBases
import Definitions.hex_be.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowFormClassSumPrincipalEqCardMulLevelStatement
import Definitions.hex_67.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChainLevelFamilyExtension
import Definitions.hex_94.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsTrueColsRowInt
import Definitions.hex_e9.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivFormsTie
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.R3
open scoped ComplexOrder Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ColTie
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (P : LevFam X.E X.K R.r Pr.vGs) (hX : X.Ok)

theorem GlobalTheory.Mem.ColTie.ipK_zOf (x y : Fin (dimP W Ch sel mu P hX) → X.K) :
    ipK W Ch sel mu P hX (zOf W Ch sel mu P hX x) (zOf W Ch sel mu P hX y) =
      (csdK W Ch sel mu hX).csum (formK W Ch sel mu P hX x).1 (formK W Ch sel mu P hX y).1 := by sorry
