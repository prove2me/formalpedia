-- Prove2me | Theorems.hex_5a.hex_24.Thm_GlobalTheory_CompanionTheory_BZShell_SwapPair_exists_pairing_cast
-- name    : GlobalTheory.CompanionTheory.BZShell.SwapPair.exists_pairing_cast
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:42:50.002292+00:00
-- url     : https://prove2.me/theorems/5a248cb2-12e9-509b-b6ab-a8c7dacfafbf
-- title:
--   Swap Pair: exists pairing cast
-- statement:
--   The Swap Pair construction uses the exists pairing cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvariantPairingSegmentProduct.lean#L134-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvariantPairingSegmentProduct.lean#L134-L144

import Mathlib
import Definitions.hex_8f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulVec
import Definitions.hex_44.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnlinkedCommuteOfIrreducible
import Definitions.hex_a7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestDerivativeOfProduct
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_e8.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingSegmentProduct
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_4e.hex_92.Thm_GlobalTheory_CompanionTheory_LeibOrd_Chain_tw
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil GlobalTheory.JHMult GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.CompanionTheory.BZSegComm GlobalTheory.CompanionTheory.BZShell
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZShell GlobalTheory.CompanionTheory.BZShell.SwapPair
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.CompanionTheory.BZShell.SwapPair.exists_pairing_cast (m : ℕ) (σ : IrrRep (GL (Fin (m + 1)) k))
    (hirr : (multiProd (GlobalTheory.Published.consecBlocks 2 (m + 1)) (segTerm σ.ρ 2)).IsIrreducible) {N : ℕ}
    (h : (m + 1) + (m + 1) = N) :
    ∃ B : ((((gOf σ).tw 1).prod (gOf σ)).cast h).V →ₗ[ℂ]
        (((gDual σ).prod ((gDual σ).tw (-1))).cast h).V →ₗ[ℂ] ℂ,
      (∀ g v v', B ((((gOf σ).tw 1).prod (gOf σ)).cast h |>.ρ g v)
        (((gDual σ).prod ((gDual σ).tw (-1))).cast h |>.ρ g v') = B v v') ∧
      ∀ v, v ≠ 0 → ∃ v', B v v' ≠ 0 := by sorry
