-- Prove2me | Theorems.hex_50.hex_9b.Thm_QMAPerfectCompleteness_Main_ReverseCompiler_compileVerifier_acceptanceOperator
-- name    : QMAPerfectCompleteness.Main.ReverseCompiler.compileVerifier_acceptanceOperator
-- status  : Proved
-- author  : @Dorian Rudolph
-- created : 2026-11-14T16:43:30.215583+00:00
-- url     : https://prove2.me/theorems/509b5b3a-9a8d-483e-bf8c-9d96f249734b
-- title:
--   Exact acceptance preservation by the HT-to-HP compiler
-- statement:
--   For every Hadamard–Toffoli verifier V, replacing each Toffoli by the literal seventeen-gate H/controlled-P circuit preserves its acceptance operator:
--
--   $$
--   E_{\operatorname{HPcompile}(V)}=E_V.
--   $$
--
--   The compiler introduces no extra wires and leaves proof, ancilla, and output registers unchanged. The identity therefore preserves the acceptance probability of every proof and supplies the exact gate conversion used in the reverse class inclusion.
-- source:
--   Auxiliary formalization source: commit bbe19efbde567e5c8f7fe21655fd0c4da3573e4d, Solutions/ReverseCompiler.lean:71–74. Paper context: Sabee Grewal and Dorian Rudolph, QMA has perfect completeness, user-provided main.tex. Auxiliary exact reverse gate-compilation identity for the reverse inclusion in Theorem 1.1.

/- Generated from Solutions.ReverseCompiler by authoritative Stage-2 skeleton subtraction.
Original explanatory text, declaration names and scoped commands are retained.
Only selected proof cuts, import rewrites and fact-indexed platform edits are applied. -/
import Definitions.hex_df.hex_5a.Def_QMAPerfectCompleteness_Main_Gates
import Definitions.hex_21.hex_50.Def_QMAPerfectCompleteness_Main_Cyclic
import Definitions.hex_20.hex_fe.Def_QMAPerfectCompleteness_Main_Compiler
import Definitions.hex_ef.hex_a0.Def_QMAPerfectCompleteness_Main_Classes
import Definitions.hex_41.hex_22.Def_QMAPerfectCompleteness_Proof_BlockEncoding
import Definitions.hex_6a.hex_b3.Def_QMAPerfectCompleteness_Proof_CircuitUnitary
import Definitions.hex_28.hex_49.Def_QMAPerfectCompleteness_Proof_Cyclic
import Definitions.hex_80.hex_3d.Def_QMAPerfectCompleteness_Proof_EuclideanStates
import Definitions.hex_b6.hex_38.Def_QMAPerfectCompleteness_Proof_GateCompilation
import Definitions.hex_58.hex_2c.Def_QMAPerfectCompleteness_Proof_HPToffoli
import Definitions.hex_e7.hex_6d.Def_QMAPerfectCompleteness_Proof_HadamardToffoli
import Definitions.hex_59.hex_ec.Def_QMAPerfectCompleteness_Proof_RawCircuitEncoding
import Definitions.hex_1c.hex_e1.Def_QMAPerfectCompleteness_Proof_RealSimulation
import Definitions.hex_de.hex_32.Def_QMAPerfectCompleteness_Proof_ReverseCompiler
import Definitions.hex_17.hex_44.Def_QMAPerfectCompleteness_Proof_ReversibleGadgets
import Definitions.hex_af.hex_fb.Def_QMAPerfectCompleteness_Proof_VerifierEncoding



/-! Exact HT-to-HP compilation without additional wires. Each Toffoli is replaced by
its literal seventeen-gate H/controlled-P synthesis. -/
open Matrix
set_option backward.isDefEq.respectTransparency false
namespace QMAPerfectCompleteness.Main.ReverseCompiler
end QMAPerfectCompleteness.Main.ReverseCompiler
section
open QMAPerfectCompleteness QMAPerfectCompleteness.Main QMAPerfectCompleteness.Main.ReverseCompiler
open HPToffoli ReversibleGadgets

theorem QMAPerfectCompleteness.Main.ReverseCompiler.compileVerifier_acceptanceOperator (V : Verifier gatesHT) :
    (compileVerifier V).acceptanceOperator = V.acceptanceOperator := by sorry
