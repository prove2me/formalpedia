-- Prove2me | Theorems.hex_5d.hex_33.Thm_PositivityTheory_Rg_Rsw_L_LGenK_prime_valuation_ne_top
-- name    : PositivityTheory.Rg.Rsw.L.LGenK.prime_valuation_ne_top
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T19:03:12.940658+00:00
-- url     : https://prove2.me/theorems/5d33a563-1df1-580b-8a57-567afc35a95d
-- title:
--   LGen K: prime valuation ne top
-- statement:
--   The LGen K construction uses the prime valuation ne top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LGenKC.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LGenKC.lean#L49-L54

import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemStabLocStdLatticeIffHtFinEqOne
import Definitions.hex_fe.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTraceZeroLocalNormMulIntegralUnit
import Definitions.hex_af.hex_4e.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LGenKB
import Definitions.hex_3c.hex_35.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LGenKC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LGenK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (v : HeightOneSpectrum (𝓞 F))

theorem PositivityTheory.Rg.Rsw.L.LGenK.prime_valuation_ne_top (τ : E →ₐ[F] FvBar F v) : p0 v τ ≠ ⊤ := by sorry
