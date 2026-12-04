-- Prove2me | Theorems.hex_98.hex_b5.Thm_Formalism_L2_Col_nonVanSym_of
-- name    : Formalism.L2.Col.nonVanSym_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:11:13.210781+00:00
-- url     : https://prove2.me/theorems/98b55dcc-8d4e-5593-9550-ec7e989bc616
-- title:
--   Col: non Van Sym of
-- statement:
--   The Col construction uses the non Van Sym of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainOneB.lean#L277-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainOneB.lean#L277-L285

import Definitions.hex_e9.hex_9b.Def_Formalism_LocalToGlobal_Columns_ChainOne
import Definitions.hex_7d.hex_fd.Def_Formalism_LocalToGlobal_Columns_ChainInstS
import Definitions.hex_89.hex_bf.Def_Formalism_LocalToGlobal_Columns_ChainOneB
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
variable {Ch sel mu cst}

theorem Formalism.L2.Col.nonVanSym_of (σ : X.K →+* ℂ) {m2 : ℕ} (hB : OcbBase Ch sel mu cst m2) (hQ : ∀ P : rowSG Pr sel mu, P.1 ∈ Pr.vGs)
    (c2 : ResidueFieldUnfoldingNonzero) (b2 : ReductionExistsInLatticeStabilizer Ch sel mu cst σ m2) : NonVanSym Ch sel mu cst m2 := by sorry
