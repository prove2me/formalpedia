-- Prove2me | Theorems.hex_c0.hex_e0.Thm_Formalism_L2_Ker_cstC_ok
-- name    : Formalism.L2.Ker.cstC_ok
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T03:16:44.448027+00:00
-- url     : https://prove2.me/theorems/c0e0ff69-aff0-5970-a799-99043847ccd8
-- title:
--   Ker: cst C ok
-- statement:
--   The Ker construction uses the cst C ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/XiEquivOf.lean#L26-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/XiEquivOf.lean#L26-L37

import Mathlib
import Definitions.hex_f6.hex_ad.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_GlobTied
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_71.hex_eb.Def_Formalism_LocalToGlobal_Columns_ChainOneP
import Definitions.hex_56.hex_43.Def_Formalism_LocalToGlobal_Columns_ExistsYOfOfMemYbSet
import Definitions.hex_10.hex_c5.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_XiEquivOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S : Set ℕ) (Gc : ChGlob X R.m)

theorem Formalism.L2.Ker.cstC_ok {n : ℕ} (hn : 1 ≤ n) (hPr : Pr.Ok) (hCh : Ch.Ok) (h4 : ∀ w ∈ Pr.vGs, qOf w % 4 = 1) : (cstC Ch sel S Gc n).Ok := by sorry
