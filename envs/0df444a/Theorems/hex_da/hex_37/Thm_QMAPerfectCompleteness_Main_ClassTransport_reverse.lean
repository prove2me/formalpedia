-- Prove2me | Theorems.hex_da.hex_37.Thm_QMAPerfectCompleteness_Main_ClassTransport_reverse
-- name    : QMAPerfectCompleteness.Main.ClassTransport.reverse
-- status  : Proved
-- author  : @Dorian Rudolph
-- created : 2026-11-14T16:44:21.963057+00:00
-- url     : https://prove2.me/theorems/da379395-6366-47a3-8696-8bcbdc9ecd26
-- title:
--   Exact compiler and two-copy pipeline for the reverse inclusion
-- statement:
--   Assume the HP-to-G₂, two-copy G₂ repetition, G₂-to-HT, and HT-to-HP code compilers each preserve polynomial-time generation on valid verifier codes. Then
--
--   $$
--   \operatorname{QMA}_1^{HT}\subseteq\operatorname{QMA}.
--   $$
--
--   Starting from HT completeness one and soundness 1/2, the exact pipeline HT→HP→G₂→two-copy repetition→HT→HP reaches completeness one and soundness 1/4. Weakening these thresholds gives the 2/3 and 1/3 parameters of QMA. Each runtime premise concerns valid-code generators on every input, rather than arbitrary malformed circuit strings.
-- source:
--   Auxiliary formalization source: commit bbe19efbde567e5c8f7fe21655fd0c4da3573e4d, Solutions/ClassPipeline.lean:52–68. Paper context: Sabee Grewal and Dorian Rudolph, QMA has perfect completeness, user-provided main.tex. Auxiliary exact class-assembly argument for the reverse inclusion of Theorem 1.1.

/- Generated from Solutions.ClassPipeline by authoritative Stage-2 skeleton subtraction.
Original explanatory text, declaration names and scoped commands are retained.
Only selected proof cuts, import rewrites and fact-indexed platform edits are applied. -/
import Definitions.hex_df.hex_5a.Def_QMAPerfectCompleteness_Main_Gates
import Definitions.hex_21.hex_50.Def_QMAPerfectCompleteness_Main_Cyclic
import Definitions.hex_ef.hex_a0.Def_QMAPerfectCompleteness_Main_Classes
import Definitions.hex_20.hex_fe.Def_QMAPerfectCompleteness_Main_Compiler
import Definitions.hex_3e.hex_33.Def_QAlgorithms_ClassicalStringComputability
import Definitions.hex_41.hex_22.Def_QMAPerfectCompleteness_Proof_BlockEncoding
import Definitions.hex_6a.hex_b3.Def_QMAPerfectCompleteness_Proof_CircuitUnitary
import Definitions.hex_67.hex_d5.Def_QMAPerfectCompleteness_Proof_ClassTransport
import Definitions.hex_b9.hex_b4.Def_QMAPerfectCompleteness_Proof_ConcreteUniformity
import Definitions.hex_ca.hex_8f.Def_QMAPerfectCompleteness_Proof_ControlCircuits
import Definitions.hex_28.hex_49.Def_QMAPerfectCompleteness_Proof_Cyclic
import Definitions.hex_73.hex_b1.Def_QMAPerfectCompleteness_Proof_DyadicCompiler
import Definitions.hex_0c.hex_96.Def_QMAPerfectCompleteness_Proof_DyadicEncoding
import Definitions.hex_48.hex_6e.Def_QMAPerfectCompleteness_Proof_DyadicPreservation
import Definitions.hex_80.hex_3d.Def_QMAPerfectCompleteness_Proof_EuclideanStates
import Definitions.hex_b6.hex_38.Def_QMAPerfectCompleteness_Proof_GateCompilation
import Definitions.hex_58.hex_2c.Def_QMAPerfectCompleteness_Proof_HPToffoli
import Definitions.hex_3a.hex_1c.Def_QMAPerfectCompleteness_Proof_HTCompiler
import Definitions.hex_a1.hex_0c.Def_QMAPerfectCompleteness_Proof_HTEncoding
import Definitions.hex_4f.hex_a7.Def_QMAPerfectCompleteness_Proof_HTPreservation
import Definitions.hex_e7.hex_6d.Def_QMAPerfectCompleteness_Proof_HadamardToffoli
import Definitions.hex_10.hex_31.Def_QMAPerfectCompleteness_Proof_PolyTimeComposition
import Definitions.hex_59.hex_ec.Def_QMAPerfectCompleteness_Proof_RawCircuitEncoding
import Definitions.hex_1c.hex_e1.Def_QMAPerfectCompleteness_Proof_RealSimulation
import Definitions.hex_ec.hex_91.Def_QMAPerfectCompleteness_Proof_Repetition
import Definitions.hex_34.hex_98.Def_QMAPerfectCompleteness_Proof_RepetitionCircuit
import Definitions.hex_76.hex_c3.Def_QMAPerfectCompleteness_Proof_RepetitionEncoding
import Definitions.hex_de.hex_32.Def_QMAPerfectCompleteness_Proof_ReverseCompiler
import Definitions.hex_17.hex_44.Def_QMAPerfectCompleteness_Proof_ReversibleGadgets
import Definitions.hex_af.hex_fb.Def_QMAPerfectCompleteness_Proof_VerifierEncoding

/- Namespace registrations retained from original proof-only imports. -/
namespace QMAPerfectCompleteness.Main.DiagonalProof
end QMAPerfectCompleteness.Main.DiagonalProof



/-! The exact gate-choice and constant-amplification pipeline, with only the specific
code-generator runtime obligations as explicit hypotheses. -/
namespace QMAPerfectCompleteness.Main.ClassTransport
end QMAPerfectCompleteness.Main.ClassTransport
section
open QMAPerfectCompleteness QMAPerfectCompleteness.Main QMAPerfectCompleteness.Main.ClassTransport

theorem QMAPerfectCompleteness.Main.ClassTransport.reverse
    (hD : UniformOnVerifierCodes gatesHP DyadicCompiler.executableCompile)
    (hR : UniformOnVerifierCodes gatesG2 (Repetition.Encoding.executableCompile 2))
    (hHT : UniformOnVerifierCodes gatesG2 HTCompiler.executableCompile)
    (hHP : UniformOnVerifierCodes gatesHT ReverseCompiler.executableCompile) :
    QMA1 gatesHT ⊆ QMA := by sorry
