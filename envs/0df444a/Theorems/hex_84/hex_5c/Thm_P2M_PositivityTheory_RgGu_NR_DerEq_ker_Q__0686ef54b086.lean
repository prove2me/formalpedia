-- Prove2me | Theorems.hex_84.hex_5c.Thm_P2M_PositivityTheory_RgGu_NR_DerEq_ker_Q__0686ef54b086
-- name    : P2M_PositivityTheory_RgGu_NR_DerEq_ker_Q__0686ef54b086
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:35:53.515352+00:00
-- url     : https://prove2.me/theorems/845ca0dd-3664-5514-bdbc-9aefdddfae6b
-- title:
--   P2 M Positivity Theory Rg Gu NR Der Eq ker Q  0686ef54b086: P2 M Positivity Theory Rg Gu NR Der Eq ker Q  0686ef54b086
-- statement:
--   The P2 M Positivity Theory Rg Gu NR Der Eq ker Q  0686ef54b086 construction uses the P2 M Positivity Theory Rg Gu NR Der Eq ker Q  0686ef54b086 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/ComapTwKer.lean#L257-L394
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/ComapTwKer.lean#L257-L394

import Definitions.hex_f0.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_Complementary
import Definitions.hex_8e.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetPhiMinusEquiv
import Definitions.hex_49.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicTwistedKernelDerivativeZeroStatement
import Definitions.hex_c6.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionMirabolicTwistedKernelStatement
import Definitions.hex_5f.hex_e0.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_ComapTwKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir
noncomputable section
open PositivityTheory PositivityTheory.RgGu PositivityTheory.RgGu.NR PositivityTheory.RgGu.NR.DerEq
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_PositivityTheory_RgGu_NR_DerEq_ker_Q__0686ef54b086 (ψ : AddChar k Circle) {n t N : ℕ} (h : n + t = N) {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V) :
    LinearMap.ker (Q' k ψ h π) = twKer π (derUnip k N n) (derChar k ψ N n) := by sorry

alias «PositivityTheory».«RgGu».«NR».«DerEq».«ker_Q'» := P2M_PositivityTheory_RgGu_NR_DerEq_ker_Q__0686ef54b086
