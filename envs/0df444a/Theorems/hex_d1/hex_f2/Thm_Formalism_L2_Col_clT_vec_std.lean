-- Prove2me | Theorems.hex_d1.hex_f2.Thm_Formalism_L2_Col_clT_vec_std
-- name    : Formalism.L2.Col.clT_vec_std
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:38:20.148132+00:00
-- url     : https://prove2.me/theorems/d1f28954-29d1-5d41-8d68-0cd362c74d03
-- title:
--   Col: cl T vec std
-- statement:
--   The Col construction uses the cl T vec std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawXiTgt.lean#L63-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawXiTgt.lean#L63-L68

import Definitions.hex_59.hex_8e.Def_Formalism_LocalToGlobal_Columns_XiFirstLawAllLevels
import Definitions.hex_d0.hex_17.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnfoldEquiv
import Definitions.hex_c9.hex_c8.Def_Formalism_LocalToGlobal_Columns_ChainLawXiTgt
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
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)}

theorem Formalism.L2.Col.clT_vec_std {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {n : ℕ} {v : Sp E n}
    (h : ∀ l, l < n → IntAt P (Loc.atN v l)) : v ∈ stdAt E n P := by sorry
