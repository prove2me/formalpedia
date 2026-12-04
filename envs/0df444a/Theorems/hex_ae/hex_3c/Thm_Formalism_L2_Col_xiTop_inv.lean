-- Prove2me | Theorems.hex_ae.hex_3c.Thm_Formalism_L2_Col_xiTop_inv
-- name    : Formalism.L2.Col.xiTop_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:30:42.958646+00:00
-- url     : https://prove2.me/theorems/ae3c95cc-9b63-5bcd-b9b3-b2ad35383050
-- title:
--   Col: xi Top inv
-- statement:
--   The Col construction uses the xi Top inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CpTopEquivOnOf.lean#L20-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CpTopEquivOnOf.lean#L20-L71

import Definitions.hex_d8.hex_eb.Def_Formalism_LocalToGlobal_Columns_XtSumSingle
import Definitions.hex_f1.hex_a1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivConcrete
import Definitions.hex_ff.hex_ed.Def_Formalism_LocalToGlobal_Columns_CpTopEquivOnOf
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) {u : Pr.Word}
open Classical

theorem Formalism.L2.Col.xiTop_inv (hX : X.Ok) (hPr : Pr.Ok) (hc : cst.Ok) (hQ : QE sel (mu : Chr X.F X.E X.K) = ∅) {i : ℕ} (hn : TopNum R i)
    (p : ChPt (R := R) sel mu u i) (Y : Set (Sp X.E (R.N i))) (p' : ChPt (R := R) sel mu u (i + 1))
    (x z : HomE X.E (R.N i) (R.N (i + 1))) (hYm : Y ∈ ybSet sel mu cst p.deco.1.N)
    (hz : z ∈ mulLat (cBof sel mu cst u) (homAt (Sall sel mu u) p.deco.1.N p'.deco.1.N)) :
    XiTop Ch sel mu cst i p Y p' (x + z) = XiTop Ch sel mu cst i p Y p' x := by sorry
