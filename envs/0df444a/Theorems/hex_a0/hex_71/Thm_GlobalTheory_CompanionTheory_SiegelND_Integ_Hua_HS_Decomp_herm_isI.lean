-- Prove2me | Theorems.hex_a0.hex_71.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Hua_HS_Decomp_herm_isI
-- name    : GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS.Decomp.herm_isI
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:53:24.159939+00:00
-- url     : https://prove2.me/theorems/a071a34e-4086-54ef-9c36-40b46411ad3c
-- title:
--   Decomp: herm is I
-- statement:
--   The Decomp construction uses the herm is I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DeltaBlockQuotientInjection.lean#L142-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DeltaBlockQuotientInjection.lean#L142-L157

import Mathlib
import Definitions.hex_26.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLatIntVec
import Definitions.hex_3d.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TsumCompBoundedFibresLeStatement
import Definitions.hex_bd.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeltaEqLatticeIndexStatement
import Definitions.hex_87.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LamIsLatticeStatement
import Definitions.hex_9e.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeQuotientTorsionNonzeroStatement
import Definitions.hex_cd.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorsionCardLeAbsNormPowStatement
import Definitions.hex_90.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeOfDualPairingStatement
import Definitions.hex_20.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenominatorIndexBoundStatement
import Definitions.hex_da.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenominatorNormQuadraticExtensionStatement
import Definitions.hex_dd.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPrincipalElementNormBoundStatement
import Definitions.hex_f9.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelativeNormCmAbsNormStatement
import Definitions.hex_fb.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CmConjugationPropertiesStatement
import Definitions.hex_fa.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeltaBlockQuotientInjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.CompanionTheory.SiegelND.Integ.Hua GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Integ GlobalTheory.CompanionTheory.SiegelND.Integ.Hua GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS.Decomp
variable {F E : Type} [Field F] [Field E] [Algebra F E] [NumberField E]

theorem GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS.Decomp.herm_isI (σ : E →ₐ[F] E) (hσ : ∀ x : E, IsI x → IsI (σ x)) {m : ℕ}
    (D : hermE σ (m + 1))
    (hc : ∀ a b : Fin m, IsI (D.1 a.castSucc b.castSucc))
    (hu : ∀ a : Fin m, IsI (D.1 a.castSucc (Fin.last m)))
    (hd : IsI (D.1 (Fin.last m) (Fin.last m))) (i j : Fin (m + 1)) : IsI (D.1 i j) := by sorry
