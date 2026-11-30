-- Prove2me | Theorems.hex_aa.hex_a3.Thm_P2M_PositivityTheory_RgGu_NR_DerEq_Q__equiv_1ff656c6e174
-- name    : P2M_PositivityTheory_RgGu_NR_DerEq_Q__equiv_1ff656c6e174
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:35:59.828138+00:00
-- url     : https://prove2.me/theorems/aaa30537-ce6c-5914-ad84-aa944d7d7ffb
-- title:
--   P2 M Positivity Theory Rg Gu NR Der Eq Q  equiv 1ff656c6e174: P2 M Positivity Theory Rg Gu NR Der Eq Q  equiv 1ff656c6e174
-- statement:
--   The P2 M Positivity Theory Rg Gu NR Der Eq Q  equiv 1ff656c6e174 construction uses the P2 M Positivity Theory Rg Gu NR Der Eq Q  equiv 1ff656c6e174 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/ComapTwKer.lean#L248-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/ComapTwKer.lean#L248-L250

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

theorem P2M_PositivityTheory_RgGu_NR_DerEq_Q__equiv_1ff656c6e174 (ψ : AddChar k Circle) {n t N : ℕ} (h : n + t = N) {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V) (g : GL (Fin n) k) (v : V) :
    Q' k ψ h π (π (emb₂ k (stdSum h) (g, 1)) v) = derRep k ψ h π g (Q' k ψ h π v) := by sorry

alias «PositivityTheory».«RgGu».«NR».«DerEq».«Q'_equiv» := P2M_PositivityTheory_RgGu_NR_DerEq_Q__equiv_1ff656c6e174
